#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#ifdef _WIN32
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#endif

using Mask = std::uint32_t;
using Score = std::pair<int, int>;  // Violated spines, then excess pages.
using Random = std::mt19937_64;
constexpr int max_order = 27;
constexpr int max_edges = max_order * (max_order - 1) / 2;

int pick(Random& random, int size) {
    return static_cast<int>(random() % size);
}

int count(Mask bits) {
    return __builtin_popcount(bits);
}

struct Change {
    int edge;
    int pages;
    int excess;
};

struct Flip {
    Score score;
    std::array<Change, 2 * max_order - 3> changes{};
    int size = 0;
};

struct Graph {
    int n;
    int limits[2];  // Blue, red.
    int minimum_degree = 0;
    int maximum_degree;
    int minimum_red_edges = 0;
    int red_edges = 0;
    Mask full;
    std::array<Mask, max_order> red{};
    std::vector<std::pair<int, int>> edges;
    int ids[max_order][max_order]{};
    std::array<int, max_edges> pages{};
    std::array<int, max_edges> excess{};
    std::array<int, max_edges> position{};
    std::array<bool, max_edges> locked{};
    std::vector<int> violations;
    Score score{};

    Graph(int order, int red_limit, int blue_limit)
        : n(order), limits{blue_limit, red_limit}, maximum_degree(n == 25 ? 11 : 13),
          full((Mask{1} << n) - 1) {
        position.fill(-1);
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                ids[u][v] = ids[v][u] = static_cast<int>(edges.size());
                edges.emplace_back(u, v);
            }
        }
        violations.reserve(edges.size());
    }

    bool is_red(int u, int v) const { return red[u] & (Mask{1} << v); }

    bool is_red(int edge) const {
        return is_red(edges[edge].first, edges[edge].second);
    }

    void toggle(int u, int v) {
        red_edges += is_red(u, v) ? -1 : 1;
        red[u] ^= Mask{1} << v;
        red[v] ^= Mask{1} << u;
    }

    Mask common(int u, int v, bool color) const {
        if (color) return red[u] & red[v];
        return full & ~(red[u] | red[v] | (Mask{1} << u) | (Mask{1} << v));
    }

    void update(Change change) {
        const int edge = change.edge;
        const bool was_violated = excess[edge] > 0;
        const bool now_violated = change.excess > 0;
        if (!was_violated && now_violated) {
            position[edge] = static_cast<int>(violations.size());
            violations.push_back(edge);
        } else if (was_violated && !now_violated) {
            const int last = violations.back();
            violations[position[edge]] = last;
            position[last] = position[edge];
            violations.pop_back();
            position[edge] = -1;
        }
        pages[edge] = change.pages;
        excess[edge] = change.excess;
    }

    void initialize() {
        for (int edge = 0; edge < static_cast<int>(edges.size()); ++edge) {
            const auto endpoints = edges[edge];
            const bool color = is_red(edge);
            const int p = count(common(endpoints.first, endpoints.second, color));
            const int x = std::max(0, p - limits[color]);
            update({edge, p, x});
            score.first += x > 0;
            score.second += x;
        }
    }

    Flip preview(int edge) const {
        const auto endpoints = edges[edge];
        const int u = endpoints.first;
        const int v = endpoints.second;
        const bool color = is_red(edge);
        Flip flip;
        flip.score = score;
        auto add = [&](int side, int p, bool new_color) {
            const int x = std::max(0, p - limits[new_color]);
            flip.score.first += (x > 0) - (excess[side] > 0);
            flip.score.second += x - excess[side];
            flip.changes[flip.size++] = {side, p, x};
        };
        add(edge, count(common(u, v, !color)), !color);
        // The other sides change only in triangles with two equal-color sides.
        for (int other_color = 0; other_color < 2; ++other_color) {
            const int delta = color == other_color ? -1 : 1;
            for (Mask bits = common(u, v, other_color); bits; bits &= bits - 1) {
                const int w = __builtin_ctz(bits);
                const int a = ids[u][w];
                const int b = ids[v][w];
                add(a, pages[a] + delta, other_color);
                add(b, pages[b] + delta, other_color);
            }
        }
        return flip;
    }

    void apply(int edge, const Flip& flip) {
        toggle(edges[edge].first, edges[edge].second);
        for (int i = 0; i < flip.size; ++i) update(flip.changes[i]);
        score = flip.score;
    }

    bool allowed(int edge, bool replace_removed_edge = false) const {
        if (locked[edge]) return false;
        const auto endpoints = edges[edge];
        const int u = count(red[endpoints.first]);
        const int v = count(red[endpoints.second]);
        return is_red(edge) ? u > minimum_degree && v > minimum_degree &&
                              (replace_removed_edge || red_edges > minimum_red_edges)
                            : u < maximum_degree && v < maximum_degree;
    }

    int propose(Random& random) const {
        if (pick(random, 5) == 0) return pick(random, static_cast<int>(edges.size()));
        const int spine = violations[pick(random, static_cast<int>(violations.size()))];
        if (pick(random, 4) == 0) return spine;
        const auto endpoints = edges[spine];
        const Mask candidates = common(endpoints.first, endpoints.second, is_red(spine));
        Mask bits = candidates;
        for (int rank = pick(random, count(candidates)); rank > 0; --rank) bits &= bits - 1;
        return ids[pick(random, 2) ? endpoints.first : endpoints.second][__builtin_ctz(bits)];
    }
};

// Two disjoint red edges can exchange endpoints without changing any degree.
// Intermediate single flips are internal to this move.
bool switch_edges(Graph& graph, Random& random) {
    const int first = pick(random, static_cast<int>(graph.edges.size()));
    const int second = pick(random, static_cast<int>(graph.edges.size()));
    if (graph.locked[first] || graph.locked[second] ||
        !graph.is_red(first) || !graph.is_red(second)) return false;
    int u = graph.edges[first].first;
    int v = graph.edges[first].second;
    int x = graph.edges[second].first;
    int y = graph.edges[second].second;
    if (u == x || u == y || v == x || v == y) return false;
    if (pick(random, 2)) std::swap(x, y);
    const int add1 = graph.ids[u][x];
    const int add2 = graph.ids[v][y];
    if (graph.locked[add1] || graph.locked[add2] ||
        graph.is_red(add1) || graph.is_red(add2)) return false;
    for (int edge : {first, second, add1, add2}) {
        graph.apply(edge, graph.preview(edge));
    }
    return true;
}

struct Rewire {
    int second;
    Score score;
};

Rewire preview_rewire(Graph& graph, int first, const Flip& removal, Random& random) {
    const auto endpoints = graph.edges[first];
    const int pivot = pick(random, 2) ? endpoints.first : endpoints.second;
    const int dropped = pivot == endpoints.first ? endpoints.second : endpoints.first;
    graph.apply(first, removal);
    const Mask eligible = graph.full & ~(graph.red[pivot] | (Mask{1} << pivot) | (Mask{1} << dropped));
    int next = -1;
    if (eligible) {
        Mask remaining = eligible;
        for (int rank = pick(random, count(eligible)); rank > 0; --rank) remaining &= remaining - 1;
        int edge = graph.ids[pivot][__builtin_ctz(remaining)];
        if (graph.allowed(edge)) next = edge;
    }
    const Score score = next < 0 ? removal.score : graph.preview(next).score;
    graph.apply(first, graph.preview(first));
    return {next, score};
}

// Red means two disjoint lines in the 27-line configuration of a cubic surface.
// Types 0, 1 and 2 are indexed by {i}, {i}, and {i,j}, respectively.
bool disjoint_lines(int a, int b) {
    static const std::vector<int> pair_masks = [] {
        std::vector<int> masks;
        for (int i = 0; i < 6; ++i) {
            for (int j = i + 1; j < 6; ++j) masks.push_back((1 << i) | (1 << j));
        }
        return masks;
    }();
    if (a > b) std::swap(a, b);
    if (b < 12) return a / 6 == b / 6 || a % 6 == b % 6;
    if (a < 12) return !(pair_masks[b - 12] & (1 << (a % 6)));
    return pair_masks[a - 12] & pair_masks[b - 12];
}

Graph start(Random& random, int order, const std::string& kind, const std::string& seed_bits = "") {
    Graph graph(order, 2, 9);
    if (kind == "published") {
        constexpr int seed_order = 24;
        if (seed_bits.size() != seed_order * (seed_order - 1) / 2) {
            throw std::runtime_error("Invalid published seed length");
        }
        std::size_t index = 0;
        for (int u = 0; u < seed_order; ++u) {
            for (int v = u + 1; v < seed_order; ++v) {
                const char bit = seed_bits[index++];
                if (bit == '0') continue;
                if (bit != '1' || !graph.allowed(graph.ids[u][v])) {
                    throw std::runtime_error("Invalid published seed edge");
                }
                graph.toggle(u, v);
            }
        }
        // Extend once at random. Every edge, including old ones, can then flip.
        std::vector<int> vertices;
        for (int vertex = 0; vertex < 24; ++vertex) vertices.push_back(vertex);
        for (int i = 0; i < 11; ++i) {
            std::swap(vertices[i], vertices[i + pick(random, 24 - i)]);
            const int vertex = vertices[i];
            if (graph.allowed(graph.ids[vertex][24])) graph.toggle(vertex, 24);
        }
    }
    for (const auto& edge : graph.edges) {
        const int u = edge.first;
        const int v = edge.second;
        bool red = false;
        if (kind == "random") red = pick(random, 100) < 46;
        if (kind == "bipartite") red = (u < order / 2) != (v < order / 2);
        if (kind == "schlafli") red = disjoint_lines(u, v);
        if (red && graph.allowed(graph.ids[u][v])) graph.toggle(u, v);
    }
    graph.initialize();
    return graph;
}

Graph rooted_start(const std::string& colors, const std::string& locks, int minimum, int maximum) {
    Graph graph(25, 2, 9);
    if (colors.size() != graph.edges.size() || locks.size() != graph.edges.size() ||
        (maximum != 9 && maximum != 10) || minimum != (maximum == 9 ? 8 : 6)) {
        throw std::runtime_error("Invalid rooted start parameters");
    }
    graph.minimum_degree = minimum;
    graph.maximum_degree = maximum;
    graph.minimum_red_edges = maximum == 9 ? 109 : 0;
    for (std::size_t edge = 0; edge < graph.edges.size(); ++edge) {
        if ((colors[edge] != '0' && colors[edge] != '1') ||
            (locks[edge] != '0' && locks[edge] != '1')) {
            throw std::runtime_error("Invalid rooted edge bit");
        }
        if (colors[edge] == '1') graph.toggle(graph.edges[edge].first, graph.edges[edge].second);
        graph.locked[edge] = locks[edge] == '1';
    }
    for (int v = 0; v < graph.n; ++v) {
        const int degree = count(graph.red[v]);
        if (degree < minimum || degree > maximum || (v == 0 && degree != maximum)) {
            throw std::runtime_error("Rooted start violates degree constraints");
        }
    }
    if (graph.red_edges < graph.minimum_red_edges) {
        throw std::runtime_error("Rooted start has too few red edges");
    }
    graph.initialize();
    return graph;
}

void record(const Graph& graph, int step) {
    std::cout << "{\"event\":\"best\",\"step\":" << step
              << ",\"violated_spines\":" << graph.score.first
              << ",\"excess_pages\":" << graph.score.second
              << ",\"graph\":{\"n\":" << graph.n << ",\"red_edges\":[";
    bool comma = false;
    for (const auto& edge : graph.edges) {
        if (graph.is_red(edge.first, edge.second)) {
            if (comma) std::cout << ',';
            std::cout << '[' << edge.first << ',' << edge.second << ']';
            comma = true;
        }
    }
    std::cout << "]}}" << std::endl;
}

bool anneal(Score from, Score to, int step, Random& random) {
    if (to <= from) return true;
    const double pulse = 1.0 - (step % 40000) / 40000.0;
    const double heat = 0.10 + 1.5 * pulse * pulse * pulse;
    const int uphill = to.first != from.first ? to.first - from.first : to.second - from.second;
    return std::generate_canonical<double, 53>(random) < std::exp(-uphill / heat);
}

bool memory_pressure() {
#ifdef _WIN32
    MEMORYSTATUSEX memory{};
    memory.dwLength = sizeof(memory);
    constexpr auto reserve = 2304ull * 1024 * 1024;
    return !GlobalMemoryStatusEx(&memory) || memory.ullAvailPhys < reserve;
#else
    return false;
#endif
}

void search(Graph graph, Random& random, int steps, int max_seconds, const std::string& mode) {
    if (steps < 1 || max_seconds < 1 ||
        (mode != "tabu" && mode != "anneal" && mode != "rewire")) {
        throw std::runtime_error("Invalid search parameters");
    }
    auto incumbent = graph;
    std::array<int, max_edges> taboo_until{};
    Score best = graph.score;
    record(graph, 0);
    const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(max_seconds);
    int step = 0;
    const bool rewire = mode == "rewire";
    const bool tabu = rewire || mode == "tabu";
    int perturb_at = 35000;
    int perturbations = 0;
    int degree_switches = 0;
    const char* reason = "steps";
    while (step < steps && best.first > 0) {
        if ((step & 4095) == 0 && memory_pressure()) {
            reason = "memory";
            break;
        }
        if ((step & 1023) == 0 && std::chrono::steady_clock::now() >= deadline) {
            reason = "deadline";
            break;
        }
        ++step;
        if (rewire && step >= perturb_at) {
            graph = incumbent;
            taboo_until.fill(0);
            const int flips = 4 + pick(random, 25);
            for (int flip = 0; flip < flips; ++flip) {
                if (switch_edges(graph, random)) {
                    ++degree_switches;
                } else {
                    const int edge = pick(random, static_cast<int>(graph.edges.size()));
                    if (graph.allowed(edge)) graph.apply(edge, graph.preview(edge));
                }
                if (graph.score < best) {
                    best = graph.score;
                    incumbent = graph;
                    record(graph, step);
                    if (best.first == 0) break;
                }
            }
            ++perturbations;
            perturb_at = step + 35000;
            if (best.first == 0) break;
        }
        int selected = -1;
        int selected_second = -1;
        Score chosen;
        for (int attempt = 0; attempt < (tabu ? 12 : 1); ++attempt) {
            const int edge = graph.propose(random);
            const bool paired_only = !graph.allowed(edge);
            if (paired_only && !(rewire && graph.is_red(edge) && graph.allowed(edge, true))) continue;
            const auto flip = graph.preview(edge);
            Rewire move{-1, flip.score};
            if (rewire && graph.is_red(edge) && (paired_only || pick(random, 2) == 0)) {
                move = preview_rewire(graph, edge, flip, random);
            }
            if (paired_only && move.second < 0) continue;
            const bool taboo = taboo_until[edge] > step ||
                               (move.second >= 0 && taboo_until[move.second] > step);
            if (taboo && move.score >= best) continue;
            if (selected == -1 || move.score < chosen) {
                selected = edge;
                selected_second = move.second;
                chosen = move.score;
            }
        }
        if (selected == -1 || (!tabu && !anneal(graph.score, chosen, step, random))) {
            continue;
        }
        graph.apply(selected, graph.preview(selected));
        if (selected_second >= 0) {
            graph.apply(selected_second, graph.preview(selected_second));
            taboo_until[selected_second] = step + 7 + pick(random, 11);
        }
        if (tabu) taboo_until[selected] = step + 7 + pick(random, 11);
        if (graph.score < best) {
            best = graph.score;
            incumbent = graph;
            perturb_at = step + 35000;
            record(graph, step);
        }
    }
    if (best.first == 0) reason = "found";
    std::cout << "{\"event\":\"end\",\"step\":" << step << ",\"reason\":\"" << reason << '"'
              << ",\"perturbations\":" << perturbations
              << ",\"degree_switches\":" << degree_switches
              << ",\"violated_spines\":" << best.first
              << ",\"excess_pages\":" << best.second << "}" << std::endl;
}

// Independent triangle enumeration checks the entire cache after a flip.
void check_cache(const Graph& graph) {
    std::array<int, max_edges> expected{};
    for (int u = 0; u < graph.n; ++u) {
        for (int v = u + 1; v < graph.n; ++v) {
            for (int w = v + 1; w < graph.n; ++w) {
                if (graph.is_red(u, v) == graph.is_red(u, w) &&
                    graph.is_red(u, v) == graph.is_red(v, w)) {
                    ++expected[graph.ids[u][v]];
                    ++expected[graph.ids[u][w]];
                    ++expected[graph.ids[v][w]];
                }
            }
        }
    }
    Score score{};
    for (int edge = 0; edge < static_cast<int>(graph.edges.size()); ++edge) {
        const int excess = std::max(0, expected[edge] - graph.limits[graph.is_red(edge)]);
        if (expected[edge] != graph.pages[edge] || excess != graph.excess[edge] ||
            (excess > 0) != (graph.position[edge] >= 0) ||
            (excess > 0 && graph.violations[graph.position[edge]] != edge)) {
            throw std::runtime_error("Incremental spine cache disagrees with triangles");
        }
        score.first += excess > 0;
        score.second += excess;
    }
    if (score != graph.score || score.first != static_cast<int>(graph.violations.size())) {
        throw std::runtime_error("Incremental score disagrees with triangles");
    }
}

void self_test() {
    for (int mask = 0; mask < 1024; ++mask) {
        Graph graph(5, 1, 2);
        for (int edge = 0; edge < 10; ++edge) {
            if ((mask >> edge) & 1) graph.toggle(graph.edges[edge].first, graph.edges[edge].second);
        }
        graph.initialize();
        check_cache(graph);
        for (int edge = 0; edge < 10; ++edge) {
            graph.apply(edge, graph.preview(edge));
            check_cache(graph);
            graph.apply(edge, graph.preview(edge));
            check_cache(graph);
        }
    }
    Random random(17);
    for (const auto* kind : {"random", "bipartite", "schlafli"}) {
        auto graph = start(random, 26, kind);
        for (int step = 0; step < 1024; ++step) {
            const int edge = pick(random, static_cast<int>(graph.edges.size()));
            graph.apply(edge, graph.preview(edge));
            check_cache(graph);
        }
    }
    auto graph = start(random, 25, "random");
    int paired = 0;
    for (int trial = 0; trial < 2048; ++trial) {
        const int edge = pick(random, static_cast<int>(graph.edges.size()));
        if (!graph.is_red(edge)) continue;
        const auto first = graph.preview(edge);
        const auto prior = graph.score;
        const auto move = preview_rewire(graph, edge, first, random);
        if (prior != graph.score) throw std::runtime_error("Rewire did not restore preview state");
        check_cache(graph);
        if (move.second < 0) continue;
        graph.apply(edge, first);
        if (!graph.allowed(move.second)) throw std::runtime_error("Rewire exceeds degree bound");
        graph.apply(move.second, graph.preview(move.second));
        ++paired;
        if (graph.score != move.score) throw std::runtime_error("Rewire preview disagrees with move");
        check_cache(graph);
    }
    if (paired < 300) throw std::runtime_error("Rewire control moved too few pairs");
    int switches = 0;
    for (int trial = 0; trial < 4096; ++trial) {
        std::array<int, max_order> degree{};
        for (int v = 0; v < graph.n; ++v) degree[v] = count(graph.red[v]);
        graph.locked[trial % graph.edges.size()] = true;
        if (switch_edges(graph, random)) {
            ++switches;
            for (int v = 0; v < graph.n; ++v) {
                if (degree[v] != count(graph.red[v])) throw std::runtime_error("Switch changes degree");
            }
            check_cache(graph);
        }
        graph.locked[trial % graph.edges.size()] = false;
    }
    if (switches == 0) throw std::runtime_error("Switch control moved no edges");
    std::cout << "1024 five-vertex initializations, 23552 flips and " << paired
              << " paired moves and " << switches << " degree switches cross-checked" << std::endl;
}

int main(int argc, char** argv) {
    try {
        if (argc == 2 && std::string(argv[1]) == "check") {
            self_test();
        } else if (argc == 9 && std::string(argv[1]) == "rooted") {
            Random random(std::stoull(argv[2]));
            auto graph = rooted_start(argv[5], argv[6], std::stoi(argv[7]), std::stoi(argv[8]));
            search(graph, random, std::stoi(argv[3]), std::stoi(argv[4]), "rewire");
        } else if (argc == 7 || argc == 8) {
            const int order = std::stoi(argv[1]);
            const std::string kind = argv[6];
            if ((order != 25 && order != 26) ||
                (kind != "random" && kind != "bipartite" && kind != "schlafli" &&
                 (kind != "published" || order != 25 || argc != 8))) {
                throw std::runtime_error("Invalid unrooted start parameters");
            }
            Random random(std::stoull(argv[2]));
            auto graph = start(random, order, kind, argc == 8 ? argv[7] : "");
            search(graph, random, std::stoi(argv[3]), std::stoi(argv[4]), argv[5]);
        } else {
            throw std::runtime_error(
                "Usage: heuristic check | ORDER SEED STEPS MAX_SECONDS MODE START [SEED_BITS]");
        }
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
