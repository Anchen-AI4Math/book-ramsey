// Complete one class-seven fixed incidence design and replay its exterior-row tree.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Row = uint32_t;
using Graphs = std::array<uint64_t,3>;
using Budget = std::array<int,18>;
using Domain = std::array<std::vector<Row>,19>;
const Row Free=(1u<<19)-1, Full=(1u<<25)-1;
const int pair4[6][2]={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
int pc(Row x){return __builtin_popcount(x);}
int degree(int x){return x>=19 && x<22 ? 8 : 9;}
int cap(int x,int y,bool red){return red ? 2 : degree(x)+degree(y)-14;}
Row known[25]{}, forbid_red[19]{}, solution[19]{};
int group_cap[3][4]{}, residual[6][19]{};
uint64_t support[3][19][16]{};
Graphs initial_graphs{};
Budget initial_budget{};
bool checking=false, expired=false, exact_table=false;
std::vector<unsigned char> proof;
size_t cursor=0, visited=0, node_max=0;
std::chrono::steady_clock::time_point deadline;

bool contains_red_edge(Row fixed_vertices){
    for(Row v=fixed_vertices;v;v&=v-1)
        if(known[__builtin_ctz(v)] & fixed_vertices) return true;
    return false;
}

bool initialize(){
    for(int f=19;f<25;++f){
        int slack=0;
        for(int y=0;y<25;++y) if(y!=f){
            bool red=(known[f]>>y)&1;
            int bound=cap(f,y,red);
            slack+=bound-(red ? degree(y)-1 : 0);
            int left=bound-pc(known[f]&known[y]);
            if(left<0) return false;
            if(y>=19) slack-=left;
            else residual[f-19][y]=left;
        }
        if(slack<0) return false;
        initial_budget[f-19]=slack;
    }
    if(exact_table){
        for(int i=0;i<3;++i){
            int total=0;
            for(int g=0;g<4;++g){
                initial_budget[6+4*i+g]=group_cap[i][g];
                total+=group_cap[i][g];
            }
            if(total!=initial_budget[i]) throw std::runtime_error("incorrect exact deficit sum");
        }
    }
    for(int x=0;x<19;++x){
        forbid_red[x]=1u<<x;
        for(int y=0;y<19;++y){
            Row common=known[x]&known[y];
            if(pc(common)>2 || contains_red_edge(common)) forbid_red[x]|=1u<<y;
        }
    }
    for(int g=0;g<3;++g) for(int gr=0;gr<64;++gr) if((initial_graphs[g]>>gr)&1){
        Row nr[4]{};
        for(int j=0;j<6;++j) if(gr>>j&1){
            int a=pair4[j][0],b=pair4[j][1];
            nr[a]|=1u<<b; nr[b]|=1u<<a;
        }
        for(int x=0;x<19;++x) for(Row r=0;r<16;++r){
            if(x/4==g && r!=nr[x%4]) continue;
            bool ok=true;
            for(int k=0;k<4 && ok;++k){
                int y=4*g+k;
                if(x==y) continue;
                Row cm=known[x]&known[y];
                Row in=r&nr[k];
                bool red=(r>>k)&1;
                if(pc(cm)+pc(in)>cap(x,y,red)) {ok=false;break;}
                if(red){
                    if(contains_red_edge(cm)) {ok=false;break;}
                    for(int j=0;j<4 && ok;++j) if(in>>j&1)
                        if((nr[j]&in) || (known[g*4+j]&cm)) ok=false;
                }
            }
            if(ok) support[g][x][r]|=uint64_t(1)<<gr;
        }
    }
    return true;
}

int deficit(int x,Row row,int f){
    if(!checking) return residual[f][x]-pc(row&known[19+f]);
    Row other=known[19+f], fullrow=known[x]|row;
    if((known[x]>>(19+f))&1) return 2-pc(fullrow&other);
    return 9-pc(Full&~(fullrow|other|(1u<<x)|(1u<<(19+f))));
}

bool fits(int x,Row r,const Graphs& graphs,const Budget& budget){
    for(int g=0;g<3;++g) if(!(graphs[g]&support[g][x][(r>>(4*g))&15])) return false;
    for(int f=0;f<6;++f){
        int delta=deficit(x,r,f);
        if(delta<0 || delta>budget[f]) return false;
        if(f<3){
            int g=std::min(3,x/4);
            int group_left=exact_table ? budget[6+4*f+g] : group_cap[f][g];
            if(delta>group_left) return false;
        }
    }
    return true;
}

Domain initial_domains(){
    Domain domains;
    std::array<std::vector<int>,8> by_size;
    for(int z=0;z<128;++z) by_size[pc(z)].push_back(z);
    for(int x=0;x<19;++x){
        std::array<std::vector<int>,3> parts;
        for(int g=0;g<3;++g) for(int r=0;r<16;++r){
            int delta=residual[g][x]-pc(r);
            if(support[g][x][r] && delta>=0 && delta<=group_cap[g][std::min(3,x/4)])
                parts[g].push_back(r);
        }
        int n=9-pc(known[x]);
        for(int a:parts[0]) for(int b:parts[1]) for(int c:parts[2]){
            Row low=a|(b<<4)|(c<<8);
            int nleft=n-pc(low);
            if(nleft<0 || nleft>7 || (low&forbid_red[x])) continue;
            for(int z:by_size[nleft]){
                Row r=low|(z<<12);
                if(!(r&forbid_red[x]) && fits(x,r,initial_graphs,initial_budget)) domains[x].push_back(r);
            }
        }
        std::sort(domains[x].begin(),domains[x].end());
    }
    return domains;
}

bool compatible(int x,Row r,int y,Row s){
    bool red=r>>y&1;
    if(red!=bool(s>>x&1)) return false;
    Row xr=known[x]|r, yr=known[y]|s;
    if(!checking || red) return pc(xr&yr)<=(red?2:4);
    return pc(Full&~(xr|yr|(1u<<x)|(1u<<y)))<=9;
}

bool solve(Row left,const Domain& domains,const Graphs& graphs,const Budget& budget){
    if(!left){
        if(exact_table) for(int i=6;i<18;++i) if(budget[i]) return false;
        return true;
    }
    ++visited;
    if(!checking && (visited>node_max || (visited%32==0 && std::chrono::steady_clock::now()>=deadline))){
        expired=true; return false;
    }
    int x=__builtin_ctz(left);
    if(checking){
        if(cursor==proof.size()) throw std::runtime_error("truncated tree");
        x=proof[cursor++];
        if(x>=19 || !(left>>x&1)) throw std::runtime_error("invalid tree pivot");
    } else {
        for(Row rest=left;rest;rest&=rest-1){
            int y=__builtin_ctz(rest);
            if(domains[y].size()<domains[x].size()) x=y;
        }
        proof.push_back(static_cast<unsigned char>(x));
    }
    Row rest=left^(1u<<x);
    for(Row r:domains[x]){
        Graphs ng=graphs;
        Budget nb=budget;
        for(int g=0;g<3;++g) ng[g]&=support[g][x][(r>>(4*g))&15];
        for(int f=0;f<6;++f){
            int d=deficit(x,r,f);
            nb[f]-=d;
            if(exact_table && f<3) nb[6+4*f+std::min(3,x/4)]-=d;
        }
        Domain next;
        for(Row ys=rest;ys;ys&=ys-1){
            int y=__builtin_ctz(ys);
            for(Row s:domains[y])
                if(compatible(x,r,y,s) && fits(y,s,ng,nb)) next[y].push_back(s);
        }
        solution[x]=r;
        if(solve(rest,next,ng,nb)) return true;
        if(expired) return false;
    }
    return false;
}

int main(int argc,char** argv){
    if(argc!=3 && argc!=4) return 2;
    for(auto& m:known) if(!(std::cin>>m)) return 3;
    for(auto& row:group_cap) for(auto& k:row) if(!(std::cin>>k)) return 3;
    for(auto& g:initial_graphs) if(!(std::cin>>g)) return 3;
    std::string variant;
    if(std::cin>>variant){
        if(variant!="exact") return 3;
        exact_table=true;
    }
    checking=std::string(argv[2])=="replay";
    if(checking){
        std::ifstream input(argv[1],std::ios::binary);
        if(!input) return 4;
        proof.assign(std::istreambuf_iterator<char>(input),std::istreambuf_iterator<char>());
    } else {
        if(argc!=4) return 2;
        deadline=std::chrono::steady_clock::now()+std::chrono::milliseconds(int(1000*std::stod(argv[2])));
        node_max=std::stoul(argv[3]);
    }
    bool sat=false;
    if(initialize()) sat=solve(Free,initial_domains(),initial_graphs,initial_budget);
    if(checking){
        if(sat || cursor!=proof.size()) return 5;
        std::cout<<"replayed "<<visited<<"\n";
    } else if(sat){
        std::cout<<"witness "<<visited;
        for(auto r:solution) std::cout<<" "<<r;
        std::cout<<"\n";
    } else if(expired){
        std::cout<<"unknown "<<visited<<"\n";
    } else {
        std::ofstream output(argv[1],std::ios::binary);
        output.write(reinterpret_cast<const char*>(proof.data()),proof.size());
        if(!output) return 6;
        std::cout<<"tree "<<visited<<"\n";
    }
}
