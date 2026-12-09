// Exact repair of a labelled seed. A forbidden book must lose at least one edge.
#include <algorithm>
#include <array>
#include <bitset>
#include <chrono>
#include <iostream>
#include <vector>
using namespace std;
using EdgeSet=bitset<496>;
struct Solver{
    int n,red,blue,radius;
    unsigned full;
    array<unsigned,32> row{};
    int id[32][32]{};
    vector<pair<int,int>> ends;
    long long nodes=0;
    chrono::steady_clock::time_point stop;
    int dfs(int left,EdgeSet fixed){
        if((++nodes%4096)==0 && chrono::steady_clock::now()>=stop) return -1;
        vector<int> chosen;
        EdgeSet packing;
        int lower=0;
        for(int v=1;v<n;v++) for(int u=0;u<v;u++){
            bool r=(row[u]>>v)&1;
            int k=r?red:blue;
            unsigned pages=r?(row[u]&row[v]):(full&~(row[u]|row[v]|(1u<<u)|(1u<<v)));
            if(__builtin_popcount(pages)<k)continue;
            if(!left)return 0;
            EdgeSet mutable_book;
            vector<int> choices;
            auto add=[&](int e){if(!fixed[e]){mutable_book.set(e);choices.push_back(e);}};
            add(id[u][v]);
            for(int i=0;i<k;i++){
                int w=__builtin_ctz(pages);pages&=pages-1;
                add(id[u][w]); add(id[v][w]);
            }
            if(choices.empty())return 0;
            if((mutable_book&packing).none()){
                packing|=mutable_book;
                if(++lower>left)return 0;
            }
            if(chosen.empty()||choices.size()<chosen.size())chosen=choices;
        }
        if(chosen.empty())return 1;
        for(int e:chosen){
            int u=ends[e].first,v=ends[e].second;
            fixed.set(e);
            row[u]^=1u<<v;row[v]^=1u<<u;
            int res=dfs(left-1,fixed);
            if(res!=0)return res;
            row[u]^=1u<<v;row[v]^=1u<<u;
            // Earlier edges in this exact book now stay fixed in later siblings.
        }
        return 0;
    }
};
int main(){
    Solver s;
    int m,seconds;
    if(!(cin>>s.n>>s.red>>s.blue>>s.radius>>seconds>>m) || s.n<2 || s.n>31 || min(s.red,s.blue)<1) return 2;
    s.full=(1u<<s.n)-1;
    for(int v=1;v<s.n;v++)for(int u=0;u<v;u++){
        s.id[u][v]=s.id[v][u]=s.ends.size();s.ends.push_back({u,v});
    }
    while(m--){int u,v;cin>>u>>v;s.row[u]|=1u<<v;s.row[v]|=1u<<u;}
    s.stop=chrono::steady_clock::now()+chrono::seconds(seconds);
    int result=s.dfs(s.radius,{});
    cout<<result<<" "<<s.nodes<<"\n";
    if(result==1) for(auto e:s.ends)if((s.row[e.first]>>e.second)&1)cout<<e.first<<" "<<e.second<<"\n";
}
