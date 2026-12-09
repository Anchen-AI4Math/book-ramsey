// Input: n, number of red edges, positive book sizes s,t, then zero-based endpoints.
#include <iostream>
#include <vector>
#include <cstdint>
using namespace std;
int main() {
    int n,m,s,t;
    if (!(cin>>n>>m>>s>>t) || n<1 || m<0 || s<1 || t<1) return 2;
    int words=(n-1)/64+1;
    vector<vector<uint64_t>> row(n,vector<uint64_t>(words));
    for(int e=0;e<m;e++){
        int i,j;
        if(!(cin>>i>>j) || i<0 || j<0 || i>=n || j>=n || i==j ||
           ((row[i][j/64]>>(j%64))&1)) return 2;
        row[i][j/64]|=uint64_t(1)<<(j%64);
        row[j][i/64]|=uint64_t(1)<<(i%64);
    }
    long long bad=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){
        bool red=(row[i][j/64]>>(j%64))&1;
        int pages=red?0:-2;
        for(int k=0;k<words;k++){
            uint64_t bits=red?(row[i][k]&row[j][k]):~(row[i][k]|row[j][k]);
            if(k==words-1 && n%64) bits&=(uint64_t(1)<<(n%64))-1;
            pages+=__builtin_popcountll(bits);
        }
        cout<<i<<" "<<j<<" "<<red<<" "<<pages<<"\n";
        bad+=pages>=(red?s:t);
    }
    return bad?1:0;
}
