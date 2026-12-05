#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
struct Mask{U a,b;};
Mask operator&(Mask s,Mask t){return {s.a&t.a,s.b&t.b};}
int weight(Mask m){return std::popcount(m.a)+std::popcount(m.b);}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 std::ifstream f(argv[1]);std::string s;bool K[70][70];Mask zero[70]{};
 for(int i=0;i<70;++i){if(!(f>>s)||s.size()!=70)return 3;for(int j=0;j<70;++j){
   if(s[j]!='0'&&s[j]!='1')return 3;
   K[i][j]=(s[j]=='1');if(!K[i][j]){if(i<64)zero[j].a|=U(1)<<i;else zero[j].b|=U(1)<<(i-64);}
 }}
 std::ofstream out(argv[2]);std::set<std::vector<int>> distinct;
 int maxh[71]{}; U counts[71]{};
 for(int start:{0,35})for(int a=start;a<start+35;++a)for(int b=a+1;b<start+35;++b)for(int c=b+1;c<start+35;++c){
   std::vector<int> js,pick;
   for(int j=0;j<70;++j)if(!K[a][j]&&!K[b][j]&&!K[c][j])js.push_back(j);
   auto rec=[&](auto&& self,unsigned j,Mask rows)->void{
     int t=int(pick.size()),h=weight(rows);
     if(h<5)return;
     if(t>=5){
       maxh[t]=std::max(maxh[t],h);++counts[t];
       if(t>=7 && h>=7 && distinct.insert(pick).second){
         out<<t<<" "<<h;
         for(int v:pick)out<<" "<<v;
         for(int i=0;i<70;++i)if(i<64?(rows.a>>i&1):(rows.b>>(i-64)&1))out<<" "<<i;
         out<<"\n";
       }
     }
     for(unsigned k=j;k<js.size();++k){
       pick.push_back(js[k]);self(self,k+1,rows&zero[js[k]]);pick.pop_back();
     }
   };
   rec(rec,0,{~U(0),63});
 }
 for(int t=5;t<=70 && maxh[t];++t)std::cout<<t<<":"<<maxh[t]<<" ";
 std::cout<<"\nrecorded "<<distinct.size()<<" column sets"<<std::endl;
}
