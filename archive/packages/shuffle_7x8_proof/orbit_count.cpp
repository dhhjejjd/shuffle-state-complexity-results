#include <cstdio>
#include <unordered_set>
#include <cstring>
#include <cstdint>
#include <bit>
#include <functional>
#include <cstdlib>
#include <algorithm>
#include <array>
using namespace std;
using U=unsigned long long;
static_assert(sizeof(U)==8);
struct Bits{U lo=0,hi=0;};
Bits operator&(Bits a,Bits b){return {a.lo&b.lo,a.hi&b.hi};}
void add(Bits& a,int v){if(v<64)a.lo|=1ULL<<v;else a.hi|=1ULL<<(v-64);}

int pc(int x){return std::popcount(static_cast<unsigned>(x));}
int idx(U v){return std::countr_zero(v);}
Bits tiesOk[64],after[128],must[128],avoid[128],eligible;
int rows[8],cols[7],kval[128];
U targets=0;
const U fact[9]={1,1,2,6,24,120,720,5040,40320};
U labeled=0,unrestrictedLabeled=0,trueClasses=0;
bool relaxed=false;
unordered_set<U> visited;
U packed(const int* r){U key=0;for(int i=0;i<8;i++)key=key*128+r[i];return key;}
void emit(){
 if(relaxed){
  U scale=40320ULL*5040ULL;
  for(int i=0,j;i<8;i=j){for(j=i+1;j<8&&pc(rows[i])==pc(rows[j]);j++);scale/=fact[j-i];}
  unrestrictedLabeled+=scale;return;
 }
 targets++;
 const U current=packed(rows);if(visited.count(current))return;
 int order[8]={0,1,2,3,4,5,6,7},stabilizer=0;
 auto orbit=[&](auto&& self,int start)->void{
  if(start<8){
   int end=start+1;while(end<8&&pc(rows[end])==pc(rows[start]))end++;
   do{self(self,end);}while(next_permutation(order+start,order+end));return;
  }
  int c[7]={},r[8]={};
  for(int i=0;i<8;i++)for(int j=0;j<7;j++)c[j]=2*c[j]+((rows[order[i]]>>j)&1);
  sort(c,c+7,greater<int>());
  for(int i=0;i<8;i++)for(int j=0;j<7;j++)r[i]|=((c[j]>>(7-i))&1)<<j;
  U code=packed(r);
  if(code==current)stabilizer++;
  for(int i=1;i<8;i++)if(kval[r[i]]<=kval[r[i-1]])return;
  visited.insert(code);
 };
 orbit(orbit,0);
 if(!stabilizer){puts("bad stabilizer");exit(1);}
 labeled+=40320ULL*5040ULL/stabilizer;trueClasses++;
}

void dfs(int l,int ties,Bits candidates){

 int ones=0,zeros=0;
 for(int j=0;j<7;j++){
  int used=pc(cols[j]);
  if(used==7)zeros|=1<<j;
  if(used+8-l==2)ones|=1<<j;
 }
 if(l==7){
  for(int j=0;j<7;j++)for(int k=0;k<j;k++){
   if((cols[j]&~cols[k])==0){ones|=1<<j;zeros|=1<<k;}
   if((cols[k]&~cols[j])==0){ones|=1<<k;zeros|=1<<j;}
  }
 }
 if(ones&zeros)return;
 Bits options=candidates&tiesOk[ties]&must[ones]&avoid[zeros];
 for(int half=0;half<2;half++){
  U vals=half?options.hi:options.lo;
  while(vals){
   int v=idx(vals)+half*64;vals&=vals-1;
   rows[l]=v;
   for(int z=v;z;z&=z-1)cols[idx(z)]|=1<<l;
   if(l==7)emit();else dfs(l+1,ties&~(v^(v>>1)),candidates&after[v]);
   for(int z=v;z;z&=z-1)cols[idx(z)]^=1<<l;
  }
 }
}
int main(){
 for(int v=0;v<128;v++){
  int rev=0;for(int i=0;i<7;i++)rev=2*rev+(v>>i&1);
  kval[v]=(7-pc(v))*128+127-rev;
  if(pc(v)>=2&&pc(v)<=6)add(eligible,v);
 }
 for(int v=0;v<128;v++)for(int w=0;w<128;w++){
  if((w&v)==v)add(must[v],w);
  if(!(w&v))add(avoid[v],w);
  if(kval[w]>kval[v]&&(w&v)!=w&&(w&v)!=v)add(after[v],w);
  if(v<64&&!(v&~w&(w>>1)))add(tiesOk[v],w);
 }
 dfs(0,63,eligible);
 
 printf("normal %llu classes %llu labeled %llu\n",targets,trueClasses,labeled);fflush(stdout);
 relaxed=true;for(auto& a:after)a={};
 for(int v=0;v<128;v++)for(int w=0;w<128;w++)if(pc(w)<=pc(v)&&(v&w)!=v&&(v&w)!=w)add(after[v],w);
 dfs(0,63,eligible);
 printf("independent labeled %llu\n",unrestrictedLabeled);
 if(labeled!=unrestrictedLabeled)return 1;

}

