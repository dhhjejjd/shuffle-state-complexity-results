#include <string>
#include <array>
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
struct Mask{U a=0,b=0;};
Mask operator&(Mask x,Mask y){return {x.a&y.a,x.b&y.b};}
Mask operator|(Mask x,Mask y){return {x.a|y.a,x.b|y.b};}
int size(Mask x){return std::popcount(x.a)+std::popcount(x.b);}
Mask unit(int j){return j<64?Mask{U(1)<<j,0}:Mask{0,U(1)<<(j-64)};}
struct Pair{int a,b;Mask endpoints,eq;};
struct Audit{
 Mask row[70]{};std::vector<Pair> pairs;int k;U nodes=0;
 void build(){for(int i=0;i<70;++i)for(int j=0;j<i;++j)
   pairs.push_back({i,j,unit(i)|unit(j),{~(row[i].a^row[j].a),63&~(row[i].b^row[j].b)}});
 }
 // A common set of k fixed opposite labels would allow at least ten disjoint pairs.
 bool fixed(Mask E,const std::vector<int>& pool,int need){
   ++nodes;if(!need)return true;
   std::vector<int> options;Mask vertices{};
   for(int i:pool){auto&p=pairs[i];if(size(E&p.eq)>=k){options.push_back(i);vertices=vertices|p.endpoints;}}
   if(int(options.size())<need || size(vertices)<2*need)return false;
   if(size(E)==k){
     // pool may forbid previously used labels. Counting all remaining vertices
     // by trace class upper-bounds any matching in this pool.
     std::vector<std::pair<U,U>> sig;
     for(int i=0;i<70;++i)if(size(vertices&unit(i))){auto m=row[i]&E;sig.push_back({m.a,m.b});}
     std::sort(sig.begin(),sig.end());int cap=0;
     for(unsigned i=0;i<sig.size();){unsigned j=i+1;while(j<sig.size()&&sig[i]==sig[j])++j;cap+=(j-i)/2;i=j;}
     if(cap<need)return false;
   }
   for(unsigned a=0;a+need<=options.size();++a){
     int i=options[a];std::vector<int> next;
     for(unsigned b=a+1;b<options.size();++b)if(!size(pairs[i].endpoints&pairs[options[b]].endpoints))next.push_back(options[b]);
     if(fixed(E&pairs[i].eq,next,need-1))return true;
   }
   return false;
 }
 // Row signature counts on paired labels must be invariant under swapping
 // every coordinate pair at once. Interchanging axes gives the dual test.
 bool symmetric(const std::vector<int>& ids){
   int bins=1<<(2*ids.size());std::vector<int> hist(bins,0);
   for(int i=0;i<70;++i){int s=0;
     for(int p:ids){s=4*s+int(size(row[i]&unit(pairs[p].a))!=0)+2*int(size(row[i]&unit(pairs[p].b))!=0);}
     ++hist[s];
   }
   for(int s=0;s<bins;++s)if(hist[s]!=hist[((s&0x5555)<<1)|((s&0xaaaa)>>1)])return false;
   return true;
 }
 void cycles(){
   std::vector<std::vector<int>> graph(pairs.size());U edges=0,tris=0,fours=0;
   for(unsigned i=0;i<pairs.size();++i)for(unsigned j=0;j<i;++j){
     if(size(pairs[i].endpoints&pairs[j].endpoints))continue;
     if(!symmetric({int(i),int(j)}))continue;
     graph[i].push_back(j);++edges;
   }
   for(unsigned i=0;i<pairs.size();++i)for(int j:graph[i])for(int a:graph[j]){
     if(!std::binary_search(graph[i].begin(),graph[i].end(),a)||!symmetric({int(i),j,a}))continue;
     ++tris;
     for(int b:graph[a])if(std::binary_search(graph[i].begin(),graph[i].end(),b) &&
           std::binary_search(graph[j].begin(),graph[j].end(),b) && symmetric({int(i),j,a,b}))++fours;
   }
   std::cout<<"compatible sets of 2,3,4 transpositions: "<<edges<<" "<<tris<<" "<<fours<<std::endl;
 }
};
int main(int argc,char**argv){
 if(argc!=3)return 2;std::ifstream f(argv[1]);Audit both[2];std::string s;
 for(int i=0;i<70;++i){if(!(f>>s)||s.size()!=70)return 2;for(int j=0;j<70;++j){
    if(s[j]=='0')continue;if(s[j]!='1')return 2;
    both[0].row[i]=both[0].row[i]|unit(j);both[1].row[j]=both[1].row[j]|unit(i);}}
 for(auto& a:both){a.k=std::stoi(argv[2]);a.build();a.cycles();
   std::vector<int> p;for(unsigned i=0;i<a.pairs.size();++i)p.push_back(i);
   bool result=a.fixed({~U(0),63},p,10);
   std::cout<<"threshold "<<a.k<<", fixed-set obstruction survives "<<result<<", nodes "<<a.nodes<<std::endl;
 }
}
