#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U=std::uint64_t;
struct Mask {
 U l=0,h=0;
 Mask operator&(Mask o)const{return {l&o.l,h&o.h};}
 Mask operator|(Mask o)const{return {l|o.l,h|o.h};}
 Mask operator-(Mask o)const{return {l&~o.l,h&~o.h};}
 int size()const{return std::popcount(l)+std::popcount(h);}
 bool has(int i)const{return i<64?(l>>i&1):(h>>(i-64)&1);}
};
Mask unit(int i){return i<64?Mask{U(1)<<i,0}:Mask{0,U(1)<<(i-64)};}
constexpr Mask all{~U(0),63};
struct Audit{
 Mask axis[2][70]; int labels[2][7]{},value[14];Mask domain[14];Mask chosen[2]{};
 Mask allowed[14][70][14];U nodes=0;
 std::array<int,128> histogram(int side,const std::vector<int>& anchors,bool target,Mask universe)const{
   Mask blocks[128];blocks[0]=universe;int n=1;
   for(int a:anchors){
     Mask r=axis[side][target?labels[side][a]:value[7*side+a]];
     for(int k=0;k<n;++k){blocks[k+n]=blocks[k]&r;blocks[k]=blocks[k]-r;}n*=2;
   }
   std::array<int,128> freq{};for(int k=0;k<n;++k)freq[k]=blocks[k].size();return freq;
 }
 bool profile(int side)const{
   std::vector<int> anchors;
   for(int a=0;a<7;++a)if(value[7*side+a]>=0)anchors.push_back(a);
   int n=1<<anchors.size();if(n<4)return true;
   auto L=histogram(side,anchors,false,all),R=histogram(side,anchors,true,all-chosen[1-side]);
   int overlap=0;for(int m=0;m<n;++m)overlap+=std::min(L[m],R[m]);
   /* deliberately omit the singleton-fiber overlap bound in the replay */
   // Remove each preassigned source and its contributions, leaving residual bins.
   for(int a=0;a<7;++a){
     int y=value[7*(1-side)+a];if(y<0)continue;
     int src=0,dst=0;
     for(unsigned k=0;k<anchors.size();++k){int b=anchors[k];
       src|=int(axis[side][value[7*side+b]].has(labels[1-side][a]))<<k;
       dst|=int(axis[side][labels[side][b]].has(y))<<k;
     }
     if(src!=dst)return false;
     --L[src];--R[dst];++R[0];
   }
   // Each pending nonempty source must fit one residual target. For a fixed
   // coordinate all sources carrying it must fit distinct such targets.
   for(int m=1;m<n;++m)if(L[m]){
     int cap=0;for(int t=m;t<n;t=(t+1)|m)cap+=R[t];
     if(cap<L[m])return false;
   }
   
   // For each anchor and each collection of other anchors: among labels
   // carrying this anchor, "hits at least one other selected anchor" is monotone.
   for(unsigned k=0;k<anchors.size();++k)for(int b=1;b<n;++b)if(!(b>>k&1)){
     int delta=0;
     for(int m=1;m<n;++m)if((m>>k&1)&&(m&b))delta+=R[m]-L[m];
     if(delta<0)return false;
   }
   return true;
 }
 void prepare(){
   std::fill(value,value+14,-1);
   for(int s=0;s<2;++s)for(int a=0;a<7;++a)chosen[s]=chosen[s]|unit(labels[s][a]);
   for(int v=0;v<14;++v)domain[v]=all-chosen[v/7];
   for(int v=0;v<14;++v)for(int x=0;x<70;++x)for(int w=0;w<14;++w){
     int s=v/7,t=w/7,i=labels[s][v%7],j=labels[t][w%7];
     Mask m{};int limit=s==t?(axis[s][i]&axis[s][j]).size():0;
     for(int y=0;y<70;++y){
       bool ok=s==t? (x!=y && (axis[s][x]&axis[t][y]).size()<=limit):
                      (axis[s][x].has(j)==axis[t][y].has(i));
       if(ok)m=m|unit(y);
     }
     allowed[v][x][w]=m;
   }
 }
 bool visit(std::array<Mask,14> d,int depth){
   ++nodes;
   if(depth==14)return true;
   int best=-1,mn=71;
   for(int i=13;i>=0;--i)if(value[i]<0 && d[i].size()<mn){best=i;mn=d[i].size();}
   if(!mn)return false;
   for(int x=0;x<70;++x)if(d[best].has(x)){
     auto next=d;bool ok=true;
     for(int w=0;w<14;++w)if(w!=best && value[w]<0){
       next[w]=next[w]&allowed[best][x][w];if(!next[w].size()){ok=false;break;}
     }
     if(!ok)continue;
     value[best]=x;
     if(profile(best/7)&&profile(1-best/7) && visit(next,depth+1))return true;
     value[best]=-1;
   }
   return false;
 }
};
int main(int argc,char**argv){
 if(argc!=3)return 2;
 std::ifstream f(argv[1]),g(argv[2]);std::string line;Mask axis[2][70]{};
 for(int i=0;i<70;++i){
   if(!(f>>line)||line.size()!=70)return 2;
   for(int j=0;j<70;++j){if(line[j]=='0')continue;if(line[j]!='1')return 2;
    axis[0][i]=axis[0][i]|unit(j);axis[1][j]=axis[1][j]|unit(i);}
 }
 int a,b,seen=0;
 while(g>>a>>b){
   if(a!=7||b!=7)return 3;
   auto z=new Audit{};std::copy(axis[0],axis[0]+70,z->axis[0]);std::copy(axis[1],axis[1]+70,z->axis[1]);
   for(int s:{1,0})for(int i=0;i<7;++i)if(!(g>>z->labels[s][i]))return 3;
   z->prepare();std::array<Mask,14>d;std::copy(z->domain,z->domain+14,d.begin());
   bool survives=z->visit(d,0);std::cout<<"rectangle "<<++seen<<": "<<survives<<", partial states "<<z->nodes<<std::endl;
   delete z;if(survives)return 1;
 }
 return seen==6?0:4;
}
