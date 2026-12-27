// C++17, no Lean code or generated certificates. Vertices are numbered from zero.
// Enumerate undirected connected 2-regular subgraphs of K_n, n <= 8.
// One bit per possible cycle length, one byte per red edge set.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Mask = uint32_t;
using Byte = uint8_t;
using Count = uint64_t;
struct Edge { int u,v; Mask bit; };
struct Board {
  int n, variables=0;
  bool wild;
  vector<Edge> edges;
  vector<Byte> found;
  array<int,8> degree{},adj{};
  array<int,9> totals{};
  Board(int n_, bool w):n(n_),wild(w) {
    for(int u=0;u<n;u++) for(int v=u+1;v<n;v++) {
      // Fixed maximum matching. Any other location is a vertex relabelling.
      bool common = w && v==n-1-u;
      edges.push_back({u,v,common?0u:1u<<variables++});
    }
    assert(variables==n*(n-1)/2-(w?n/2:0));
    found.resize(1u<<variables);
  }
  void enumerate(int start,int count,Mask need) {
    int used=0,partial=0;
    for(int i=0;i<n;++i) {
      if(degree[i]) used|=1<<i;
      if(degree[i]==1) partial++;
    }
    if(count && !partial) {
      int reach=used&-used,old;
      do {
        old=reach;
        for(int i=0;i<n;++i) if(reach>>i&1) reach|=adj[i];
      } while(reach!=old);
      if(reach==used) {
        assert(count>=3 && count<=n);
        totals[count]++;
        found[need]|=1u<<(count-3);
      }
      return; // a closed component cannot become part of a larger simple cycle
    }
    if(count==n) return;
    for(int i=start;i<(int)edges.size();++i) {
      auto [u,v,b]=edges[i];
      if(degree[u]==2 || degree[v]==2) continue;
      degree[u]++; degree[v]++; adj[u]|=1<<v; adj[v]|=1<<u;
      enumerate(i+1,count+1,need|b);
      degree[u]--; degree[v]--; adj[u]^=1<<v; adj[v]^=1<<u;
    }
  }
  void solve() {
    enumerate(0,0,0);
    int prod=1;
    for(int k=1;k<=n;k++) {
      prod*=n+1-k;
      if(k>=3) assert(totals[k]==prod/(2*k));
    }
    // A set of red edges supports all cycles supported by its subsets.
    Mask all=found.size()-1;
    for(Mask b=1;b<=all;b<<=1)
      for(Mask i=0;i<=all;i+=2*b)
        for(Mask j=0;j<b;j++) found[i+b+j]|=found[i+j];
    Count freq[64][64]={};
    for(Mask r=0;r<=all;r++) freq[found[r]][found[all^r]]++;
    for(int s=3;s<=8;s++) for(int t=s;t<=8;t++) {
      Count avoid=0;
      for(int a=0;a<64;a++) for(int b=0;b<64;b++)
        if(!(a>>(s-3)&1) && !(b>>(t-3)&1)) avoid+=freq[a][b];
      cout<<(wild?"wild":"ordinary")<<','<<n<<','<<s<<','<<t<<','<<found.size()<<','<<avoid<<'\n';
    }
    if(wild && (n==4 || n==7)) {
      Mask red=0;
      // n=4 wild 03,12. n=7 wild 06,15,24.
      for(auto [u,v,b]:edges) {
        if((n==4 && ((u==0 && v==1)||(u==2 && v==3))) ||
           (n==7 && v<5)) red|=b;
      }
      int k=n==4?3:6;
      assert(!((found[red]|found[all^red])>>(k-3)&1));
    }
  }
};
int main(){
  cout<<"model,n,s,t,colourings,avoiding\n";
  for(bool w:{true,false}) for(int n=0;n<=8;n++) Board(n,w).solve();
}
