// Vertices are (block in Z5, coordinate in Z5); a move flips one edge orbit.
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
struct Orbit {int i,j,d;};
struct Search {
    vector<Orbit> orbits;
    vector<vector<int>> affected;
    array<unsigned,25> row{};
    array<int,60> cost{};
    uint64_t mask=0;
    Search() {
        for(int i=0;i<5;i++) for(int j=i;j<5;j++)
            for(int d=(i==j);d<(i==j?3:5);d++) orbits.push_back({i,j,d});
        for(auto a:orbits){
            vector<int> touch;
            for(int k=0;k<60;k++){
                auto b=orbits[k];
                if(a.i==b.i||a.i==b.j||a.j==b.i||a.j==b.j) touch.push_back(k);
            }
            affected.push_back(touch);
        }
    }
    void flip(int k){
        auto a=orbits[k];
        mask^=uint64_t(1)<<k;
        for(int x=0;x<5;x++){
            int u=5*a.i+x,v=5*a.j+(x+a.d)%5;
            row[u]^=1u<<v; row[v]^=1u<<u;
        }
    }
    int pages_cost(int k) const {
        auto a=orbits[k]; int i=5*a.i,j=5*a.j+a.d;
        bool red=(row[i]>>j)&1;
        int pages=red?__builtin_popcount(row[i]&row[j]):
                      23-__builtin_popcount(row[i]|row[j]);
        return max(0,pages-(red?2:9));
    }
};
int main(int argc,char**argv){
    if(argc!=3) return 2;
    int seed=atoi(argv[1]),anneal=atoi(argv[2]);
    mt19937 rng(seed);
    int best=10000; uint64_t witness=0;
    for(int restart=0;restart<6 && best;restart++){
        Search s;
        for(int k=0;k<60;k++) if(rng()%100<40) s.flip(k);
        int score=0;
        for(int k=0;k<60;k++) score+=s.cost[k]=s.pages_cost(k);
        for(int step=0;step<140000 && best;step++){
            int move=rng()%60,delta=0;
            s.flip(move);
            array<int,60> trial;
            for(int k:s.affected[move]){
                trial[k]=s.pages_cost(k);
                delta+=trial[k]-s.cost[k];
            }
            double temp=anneal?(0.15+1.8*(1.0-(step%10000)/10000.0)):0.0;
            if(delta<=0 || (anneal && generate_canonical<double,32>(rng)<exp(-delta/temp))){
                score+=delta;
                for(int k:s.affected[move]) s.cost[k]=trial[k];
                if(score<best){best=score;witness=s.mask;}
            }else s.flip(move);
        }
    }
    cout<<best*5<<" "<<witness<<endl;
}
