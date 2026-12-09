// Red edges A_i A_(i+d), B_i B_(i+d), A_i B_(i+d) use masks a,b,x.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
int main(int argc,char** argv) {
    int p=argc>1?atoi(argv[1]):13;
    if(p<3 || p>13 || !(p%2)) return 2;
    int size=1<<p, full=size-1, inside=1<<(p/2);
    int lo=argc>2?atoi(argv[2]):0, hi=argc>3?atoi(argv[3]):size;
    if(lo<0 || hi>size || lo>=hi) return 2;
    auto rot=[&](unsigned m,int d){return int(((m<<d)|(m>>(p-d)))&full);};
    vector<int> pop(size), mask(inside);
    for(int i=1;i<size;i++) pop[i]=pop[i/2]+(i&1);
    for(int k=0;k<inside;k++) for(int d=1;d<=p/2;d++)
        if((k>>(d-1))&1) mask[k]|=(1<<d)|(1<<(p-d));
    long long covered=0,valid=0;
    int best=1000000, ba=0,bb=0,bx=0;
    for(int x=lo;x<hi;x++){
        int orbit=0, inv=0; bool canonical=true;
        for(int d=0;d<p;d++){
            int y=rot(x,d);
            if(y<x) canonical=false;
            orbit+=y==x;
            if((x>>d)&1) inv|=1<<((p-d)%p);
        }
        if(!canonical) continue;
        int weight=p/orbit;
        vector<int> same(inside);
        for(int k=0;k<inside;k++) for(int d=1;d<=p/2;d++){
            int a=mask[k], common=pop[a&rot(a,d)]+pop[x&rot(x,d)];
            bool red=(a>>d)&1;
            int pages=red?common:2*p-2-2*(pop[a]+pop[x])+common;
            same[k]+=max(0,pages-(red?2:9));
        }
        for(int i=0;i<inside;i++) for(int j=0;j<inside;j++){
            int a=mask[i],b=mask[j],score=same[i]+same[j];
            covered+=weight;
            for(int d=0;d<p && score<=best;d++){
                bool red=(x>>d)&1;
                int common=pop[a&rot(inv,d)]+pop[x&rot(b,d)];
                int pages=red?common:2*p-2-pop[a]-pop[b]-2*pop[x]+common;
                score+=max(0,pages-(red?2:9));
            }
            if(!score) valid+=weight;
            if(score<best){best=score; ba=a;bb=b;bx=x;}
        }
    }
    cout<<covered<<" "<<valid<<" "<<best*p<<" "<<ba<<" "<<bb<<" "<<bx<<endl;
}
