// One fixed vertex 24; for a feasible graph it is red to exactly one block.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
using namespace std;
int main(int argc,char** argv){
    int lo=argc>1?atoi(argv[1]):0, hi=argc>2?atoi(argv[2]):4096;
    if(lo<0||hi>4096||lo>=hi) return 2;
    auto rot=[](unsigned a,int d){return ((a<<d)|(a>>(12-d)))&4095u;};
    int best=100000,ba=0,bb=0,bx=0; long long kept=0,solutions=0;
    for(int x=lo;x<hi;x++){
        bool canonical=true;
        int stabilizer=0,inv=0;
        for(int d=0;d<12;d++){
            unsigned shift=rot(x,d);
            canonical &= shift>=unsigned(x);
            stabilizer+=shift==unsigned(x);
            if((x>>d)&1) inv|=1<<((12-d)%12);
        }
        if(!canonical) continue;
        for(int i=0;i<64;i++) for(int j=0;j<64;j++){
            unsigned a=0,b=0;
            for(int d=1;d<=6;d++){
                unsigned bits=(1u<<d)|(1u<<(12-d));
                if((i>>(d-1))&1) a|=bits;
                if((j>>(d-1))&1) b|=bits;
            }
            // WLOG apex red to A. Its red and blue spines impose these two cuts.
            if(__builtin_popcount(a)>2 || 11-__builtin_popcount(b)>9) continue;
            kept+=2*(12/stabilizer);
            array<unsigned,25> row{};
            row[24]=4095;
            for(int k=0;k<12;k++){
                row[k]=rot(a,k)|(rot(x,k)<<12)|(1u<<24);
                row[k+12]=rot(inv,k)|(rot(b,k)<<12);
            }
            int score=0;
            auto count=[&](int u,int v,int mult){
                bool red=(row[u]>>v)&1;
                int pages=red?__builtin_popcount(row[u]&row[v]):23-__builtin_popcount(row[u]|row[v]);
                score+=mult*max(0,pages-(red?2:9));
            };
            for(int d=1;d<=6 && score<=best;d++){
                count(0,d,d==6?6:12);
                count(12,12+d,d==6?6:12);
            }
            for(int d=0;d<12 && score<=best;d++) count(0,12+d,12);
            if(score==0)solutions+=2*(12/stabilizer);
            if(score<best){best=score;ba=a;bb=b;bx=x;}
        }
    }
    cout<<kept<<" "<<solutions<<" "<<best<<" "<<ba<<" "<<bb<<" "<<bx<<endl;
}
