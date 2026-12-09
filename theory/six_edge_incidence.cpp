// Exact unlabeled-column enumeration for a five by sixteen incidence matrix.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>

using namespace std;
using Five = array<int,5>;
using Counts = array<int,32>;
int pop(int x) { return __builtin_popcount(static_cast<unsigned>(x)); }

struct Search {
    Five degree{}, adj{}, target{}, order{};
    array<int,3> private_count{};
    int shared[5][5]{};
    long long nodes=0, leaves=0;
    bool found=false, limited=false, catalogue_control=false;
    Counts witness{};
    bool reciprocal=false;
    long long checked_partitions=0, completion_nodes=0;
    array<int,4> witness_groups{};
    array<int,16> witness_rows{};
    vector<array<int,32>> mask_actions;
    long long symmetry_skips=0;
    chrono::steady_clock::time_point stop;

    // Test a potential red-neighbor row for x using only E and its edges.
    bool row_exists(const Counts& counts,int mask,int d) const {
        const int k=d-1-pop(mask);
        if(k<0 || k>2+3*(d-8)) return false;
        Five cap{};
        for(int i=0;i<5;++i) {
            cap[i]=((mask>>i&1)?2:d+degree[i]-14)-pop(mask&adj[i]);
            if(cap[i]<0) return false;
        }
        vector<int> options;
        for(int m=0;m<32;++m) {
            if(pop(m&mask)>2) continue;
            for(int j=0;j<counts[m]-(m==mask);++j) options.push_back(m);
        }
        auto choose=[&](auto&& self,int start,int need)->bool {
            if(!need) return true;
            for(int j=start;j+need<=static_cast<int>(options.size());++j) {
                if(j>start && options[j]==options[j-1]) continue;
                int m=options[j];
                bool fits=true;
                for(int i=0;i<5;++i) if(m>>i&1) fits &= cap[i]>0;
                if(!fits) continue;
                for(int i=0;i<5;++i) cap[i]-=m>>i&1;
                if(self(self,j+1,need-1)) return true;
                for(int i=0;i<5;++i) cap[i]+=m>>i&1;
            }
            return false;
        };
        return choose(choose,0,k);
    }

    // A prospective group contains the four neighbors private to one
    // clique vertex. Its six internal edges must admit a common colouring.
    bool group(const array<int,4>& ix,const vector<int>& mask,const array<int,32>& grades) const {
        for(int e=0;e<5;++e) {
            int hits=0;
            for(int x:ix) hits+=mask[x]>>e&1;
            if(hits>degree[e]-7 || target[e]-hits>3*(degree[e]-7)) return false;
        }
        for(int graph=0;graph<64;++graph) {
            array<int,4> N{},max_degree{};
            int edge=0;
            for(int a=0;a<4;++a) for(int b=a+1;b<4;++b,++edge)
                if(graph>>edge&1) {N[a]|=1<<b; N[b]|=1<<a;}
            bool ok=true;
            for(int a=0;a<4 && ok;++a) {
                int m=mask[ix[a]],inside=pop(N[a]);
                if(inside>2) {ok=false;break;}
                for(int d=8;d<=10;++d) if(grades[m]>>(d-8)&1) {
                    int outside=d-1-pop(m)-inside;
                    if(outside<0 || outside>3*(d-8)) continue;
                    bool possible=true;
                    for(int e=0;e<5;++e) {
                        int common=pop(m&adj[e]);
                        for(int b=0;b<4;++b) if(N[a]>>b&1) common+=mask[ix[b]]>>e&1;
                        if(common>((m>>e&1)?2:d+degree[e]-14)) possible=false;
                    }
                    if(possible) max_degree[a]=d;
                }
                if(!max_degree[a]) ok=false;
            }
            for(int a=0;a<4 && ok;++a) for(int b=a+1;b<4;++b) {
                int common=1+pop(mask[ix[a]]&mask[ix[b]])+pop(N[a]&N[b]);
                if(common>((N[a]>>b&1)?2:max_degree[a]+max_degree[b]-14)) ok=false;
            }
            if(ok) return true;
        }
        return false;
    }

    struct Row { int bits,degree; };
    using Domains=array<vector<Row>,16>;

    Domains row_domains(const vector<int>& masks,const array<int,32>& grades) const {
        Domains base;
        Five columns{};
        for(int v=0;v<16;++v) for(int e=0;e<5;++e)
            if(masks[v]>>e&1) columns[e]|=1<<v;
        for(int v=0;v<16;++v) {
            int eligible=0;
            for(int w=0;w<16;++w)
                if(v!=w && pop(masks[w]&masks[v])<=2) eligible|=1<<w;
            for(int row=eligible;;row=(row-1)&eligible) {
                int d=1+pop(masks[v])+pop(row);
                if(d>=8 && d<=10 && (grades[masks[v]]>>(d-8)&1)) {
                    bool feasible=true;
                    for(int e=0;e<5;++e) {
                        int common=pop(adj[e]&masks[v])+pop(row&columns[e]);
                        if(common>((masks[v]>>e&1)?2:d+degree[e]-14)) feasible=false;
                    }
                    if(feasible) base[v].push_back({row,d});
                }
                if(row==0) break;
            }
        }
        return base;
    }

    bool complete(const vector<int>& masks,const array<int,4>& groups,const Domains& base) {
        ++checked_partitions;
        Domains first;
        array<int,16> owner{},chosen{};
        for(int v=0;v<16;++v) {
            for(int j=0;j<4;++j) if(groups[j]>>v&1) owner[v]=j;
            for(Row r:base[v]) {
                bool ok=true;
                for(int j=0;j<4;++j)
                    if(pop(r.bits&groups[j])>(owner[v]==j?2:r.degree-8)) ok=false;
                if(ok) first[v].push_back(r);
            }
            if(first[v].empty()) return false;
        }
        auto branch=[&](auto&& self,const Domains& domains,int live,array<int,3> quota)->bool {
            ++completion_nodes;
            if((completion_nodes&127)==0 && chrono::steady_clock::now()>=stop) {
                limited=true;return false;
            }
            if(!live) {
                witness_groups=groups; witness_rows=chosen;
                return true;
            }
            int v=-1;
            for(int i=0;i<16;++i) if((live>>i&1) &&
                (v<0 || domains[i].size()<domains[v].size())) v=i;
            int remaining=live^(1<<v);
            for(Row r:domains[v]) {
                int grade=r.degree-8;
                if(!quota[grade]) continue;
                --quota[grade];
                Domains next;
                bool ok=true;
                for(int w=0;w<16 && ok;++w) if(remaining>>w&1) {
                    int edge=r.bits>>w&1;
                    int fixed=pop(masks[v]&masks[w])+(owner[v]==owner[w]);
                    for(Row s:domains[w]) {
                        if(!quota[s.degree-8] || (s.bits>>v&1)!=edge) continue;
                        int common=fixed+pop(r.bits&s.bits);
                        if(common<=(edge?2:r.degree+s.degree-14)) next[w].push_back(s);
                    }
                    ok=!next[w].empty();
                }
                chosen[v]=r.bits;
                if(ok && self(self,next,remaining,quota)) return true;
                ++quota[grade];
                if(limited) return false;
            }
            return false;
        };
        return branch(branch,first,65535,private_count);
    }

    bool private_rows(const Counts& counts) {
        bool assigned[17][17]{};
        array<int,32> grades{};
        vector<int> masks;
        assigned[0][0]=true;
        for(int m=0;m<32;++m) if(counts[m]) {
            array<bool,3> ok{};
            for(int j=0;j<3;++j)
                ok[j]=private_count[j]>0 && row_exists(counts,m,8+j);
            if(!ok[0] && !ok[1] && !ok[2]) return false;
            for(int j=0;j<3;++j) if(ok[j]) grades[m]|=1<<j;
            masks.insert(masks.end(),counts[m],m);
            for(int copy=0;copy<counts[m];++copy)
                for(int a=private_count[0];a>=0;--a)
                    for(int b=private_count[1];b>=0;--b)
                        assigned[a][b]=(ok[2] && assigned[a][b])
                            || (ok[1] && b && assigned[a][b-1])
                            || (ok[0] && a && assigned[a-1][b]);
        }
        if(!assigned[private_count[0]][private_count[1]]) return false;
        vector<signed char> memo(65536,-1);
        array<int,4> groups{};
        Domains base;
        bool prepared=false;
        set<array<int,4>> seen;
        int inspected=0;
        auto partition=[&](auto&& self,unsigned left)->bool {
            if(!left) {
                if(!reciprocal) return true;
                array<int,4> key{};
                for(int j=0;j<4;++j) for(int v=0;v<16;++v)
                    if(groups[j]>>v&1) key[j]=32*key[j]+masks[v];
                sort(key.begin(),key.end());
                if(!seen.insert(key).second) return false;
                if(!prepared) {base=this->row_domains(masks,grades); prepared=true;}
                return this->complete(masks,groups,base);
            }
            int a=__builtin_ctz(left);
            for(int b=a+1;b<16;++b) if(left>>b&1)
                for(int c=b+1;c<16;++c) if(left>>c&1)
                    for(int d=c+1;d<16;++d) if(left>>d&1) {
                        if((++inspected&127)==0 && chrono::steady_clock::now()>=stop) { limited=true;return false; }
                        int bits=(1<<a)|(1<<b)|(1<<c)|(1<<d);
                        if(memo[bits]<0) memo[bits]=this->group({a,b,c,d},masks,grades);
                        groups[(16-pop(left))/4]=bits;
                        if(memo[bits] && self(self,left^bits)) return true;
                        if(limited) return false;
                    }
            return false;
        };
        return partition(partition,65535);
    }

    void extend(int depth,const Counts& counts) {
        if(found || limited) return;
        ++nodes;
        if((nodes&127)==0 && chrono::steady_clock::now()>=stop) { limited=true; return; }
        if(!catalogue_control) {
            int need_ten=0,need_nine_or_ten=0;
            for(int m=0;m<32;++m) if(counts[m]) {
                int possible=pop(m)+5-depth;
                if(!possible) return;
                if(possible<3) need_ten+=counts[m];
                if(possible<5) need_nine_or_ten+=counts[m];
                for(int e=0;e<5;++e) if((m>>e&1) && pop(m&adj[e])>2) return;
            }
            if(need_ten>private_count[2] || need_nine_or_ten>16-private_count[0]) return;
        }
        if(depth==5) {
            ++leaves;
            for(const auto& action:mask_actions) {
                bool smaller=false;
                for(int m=0;m<32;++m) {
                    if(counts[action[m]]==counts[m]) continue;
                    smaller=counts[action[m]]<counts[m];
                    break;
                }
                if(smaller) {++symmetry_skips;return;}
            }
            if(!catalogue_control && private_rows(counts)) { found=true; witness=counts; }
            return;
        }
        int v=order[depth],bit=1<<v;
        vector<int> active, suffix;
        for(int m=0;m<32;++m) if(counts[m]) active.push_back(m);
        suffix.resize(active.size()+1);
        for(int i=static_cast<int>(active.size())-1;i>=0;--i)
            suffix[i]=suffix[i+1]+counts[active[i]];
        Five used{};
        Counts next{};
        auto allocate=[&](auto&& self,int i,int left)->void {
            if(found || limited) return;
            if(i==static_cast<int>(active.size())) {
                if(!left) this->extend(depth+1,next);
                return;
            }
            int m=active[i],high=min(left,counts[m]);
            // A previous E pair has already used all its E-internal pages.
            for(int j=0;j<5;++j) if(m>>j&1) high=min(high,shared[v][j]-used[j]);
            for(int n=max(0,left-suffix[i+1]);n<=high;++n) {
                next[m]=counts[m]-n; next[m|bit]=n;
                for(int j=0;j<5;++j) if(m>>j&1) used[j]+=n;
                self(self,i+1,left-n);
                for(int j=0;j<5;++j) if(m>>j&1) used[j]-=n;
                if(found || limited) break;
            }
        };
        allocate(allocate,0,target[v]);
    }

    void run(int graph,double seconds) {
        int index=0;
        for(int i=0;i<5;++i) for(int j=i+1;j<5;++j,++index)
            if(graph>>index&1) { adj[i]|=1<<j; adj[j]|=1<<i; }
        for(int i=0;i<5;++i) {
            target[i]=degree[i]-pop(adj[i]);
            if(target[i]>4*(degree[i]-7)) return;
            for(int j=0;j<5;++j) if(i!=j) {
                shared[i][j]=((adj[i]>>j&1)?2:degree[i]+degree[j]-14)-pop(adj[i]&adj[j]);
                if(shared[i][j]<0) return;
            }
        }
        if(reciprocal) {
            // Permuting E preserves the problem precisely when both E's
            // internal red graph and its prescribed degrees are preserved.
            Five p={0,1,2,3,4};
            while(next_permutation(p.begin(),p.end())) {
                bool ok=true;
                for(int i=0;i<5;++i) {
                    if(degree[i]!=degree[p[i]]) ok=false;
                    for(int j=0;j<5;++j)
                        if((adj[i]>>j&1)!=(adj[p[i]]>>p[j]&1)) ok=false;
                }
                if(!ok) continue;
                array<int,32> action{};
                for(int m=0;m<32;++m) for(int i=0;i<5;++i)
                    if(m>>i&1) action[m]|=1<<p[i];
                mask_actions.push_back(action);
            }
        }
        // Put tight intersection bounds at the start of the recursion.
        int prior=0;
        for(int i=0;i<5;++i) {
            int best=-1,score=-10000;
            for(int v=0;v<5;++v) if(!(prior>>v&1)) {
                int s=pop(adj[v]);
                for(int j=0;j<5;++j) if(prior>>j&1) s+=10*(7-shared[v][j]);
                if(s>score) { best=v; score=s; }
            }
            order[i]=best; prior|=1<<best;
        }
        stop=chrono::steady_clock::now()+chrono::milliseconds(static_cast<int>(1000*seconds));
        Counts start{};start[0]=16;
        extend(0,start);
    }
};

int main(int argc,char** argv) {
    if(argc==2 && string(argv[1])=="--control") {
        Search s;
        s.catalogue_control=true;
        s.order={0,1,2,3,4};s.target.fill(2);
        for(auto& row:s.shared) fill(row,row+5,4);
        Counts initial{};initial[0]=4;
        s.stop=chrono::steady_clock::now()+chrono::seconds(5);
        s.extend(0,initial);
        if(s.limited) return 3;
        Search symmetric=s;
        symmetric.nodes=symmetric.leaves=0;
        array<int,32> exchange{};
        for(int m=0;m<32;++m) exchange[m]=(m&28)|((m&1)<<1)|((m&2)>>1);
        symmetric.mask_actions.push_back(exchange);
        symmetric.extend(0,initial);
        if(symmetric.limited || symmetric.leaves-symmetric.symmetry_skips!=204) return 9;
        Search row_test;
        row_test.degree.fill(10);
        Counts neighbors{}; neighbors[31]=1; neighbors[0]=15;
        if(!row_test.row_exists(neighbors,31,8)) return 4;
        neighbors[31]=16; neighbors[0]=0;
        if(row_test.row_exists(neighbors,31,8)) return 5;
        Search pair_test;
        pair_test.stop=chrono::steady_clock::now()+chrono::seconds(5);
        pair_test.private_count={0,16,0};
        array<int,4> groups={15,240,3840,61440};
        vector<int> masks(16,0);
        Search::Domains rows;
        for(int v=0;v<16;++v) rows[v].push_back({1<<(v^4),9});
        if(!pair_test.complete(masks,groups,rows)) return 6;
        rows[0][0].bits=0;
        if(pair_test.complete(masks,groups,rows)) return 7;
        rows[0][0].bits=1<<4;
        fill(masks.begin(),masks.end(),31);
        if(pair_test.complete(masks,groups,rows)) return 8;
        cout<<s.leaves<<'\n'; return 0;
    }
    if(argc!=11 && argc!=12) return 2;
    Search s;
    s.reciprocal=(argc==12 && string(argv[11])=="--reciprocal");
    for(int i=0;i<5;++i) s.degree[i]=stoi(argv[2+i]);
    for(int i=0;i<3;++i) s.private_count[i]=stoi(argv[7+i]);
    s.run(stoi(argv[1]),stod(argv[10]));
    cout<<(s.found?"row_open":s.limited?"time_limit":"excluded")<<' '<<s.nodes<<' '<<s.leaves;
    if(s.found) for(int n:s.witness) cout<<' '<<n;
    cout<<'\n';
    if(s.reciprocal) {
        cout<<s.checked_partitions<<' '<<s.completion_nodes<<' '<<s.symmetry_skips<<'\n';
        if(s.found) {
            for(int g:s.witness_groups) cout<<g<<' ';
            for(int r:s.witness_rows) cout<<r<<' ';
            cout<<'\n';
        }
    }
}
