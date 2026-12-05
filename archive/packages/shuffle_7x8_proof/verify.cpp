/*
 * Independent verifier for the square and the 7 by 8 rectangle.
 * Compile as C++20. Run with predecessors.bin as its argument.
 */
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using Axis = array<int,8>;
using Key = uint64_t;
using Set = unordered_set<Key>;
static array<array<Set,9>,9> supplied;
static void require(bool ok,const char* message){if(!ok)throw runtime_error(message);}
static int weight(int mask){return popcount(static_cast<unsigned>(mask));}
static Key encode(const Axis& rows,int m){Key v=0;for(int i=0;i<m;i++)v=(v<<7)|rows[i];return v;}
static bool supported(int m,int n){return (2<=m&&m<=n&&n<=7)||(m==8&&2<=n&&n<=7);}

static void replay(int m,int n,const Axis& t,const Axis& p,const Axis& f,const Axis& g){
    Axis image{};int oldSize=0,newSize=0,cols=0;
    if(m==7&&n==7){
        int moved=0;for(int i=0;i<m;i++)moved+=(f[i]!=i);
        if(moved!=1)throw runtime_error("seven-square row function is not a fold");
    }
    if(m==8&&n==7){
        int moved=0;for(int j=0;j<n;j++)moved+=(g[j]!=j);
        if(moved!=1)throw runtime_error("rectangle seven-state map is not a fold");
    }
    for(int j=0;j<n;j++)if(g[j]<0||g[j]>=n)throw runtime_error("invalid column map");
    for(int i=0;i<m;i++){
        if(f[i]<0||f[i]>=m||p[i]<=0||p[i]>=(1<<n)||t[i]<=0||t[i]>=(1<<n))
            throw runtime_error("range or empty predecessor row");
        cols|=p[i];oldSize+=weight(p[i]);newSize+=weight(t[i]);
        for(int j=0;j<n;j++)if(p[i]&(1<<j)){
            image[f[i]]|=1<<j;
            image[i]|=1<<g[j];
        }
    }
    if(cols!=(1<<n)-1||oldSize>=newSize||image!=t)
        throw runtime_error("support, descent or transition failure");
}

// The large rectangle stores a single witness per exceptional isomorphism class.
// Every ordered target gets its conjugated witness checked in its own coordinates.
static void expandRectangle(const Axis& t,const Axis& p,const Axis& f,const Axis& g){
    Set local;
    Axis rowOrder{0,1,2,3,4,5,6,7};
    for(int i=1;i<8;i++)require(weight(t[i-1])>=weight(t[i]),"unsorted degrees");
    auto permuteBlocks=[&](auto&& self,int start)->void{
        if(start<8){
            int end=start+1;
            while(end<8&&weight(t[end])==weight(t[start]))end++;
            do{self(self,end);}
            while(next_permutation(rowOrder.begin()+start,rowOrder.begin()+end));
            return;
        }
        array<int,7> colOrder{0,1,2,3,4,5,6},prefix{};
        for(int i:rowOrder)for(int j=0;j<7;j++)prefix[j]=2*prefix[j]+((t[i]>>j)&1);
        sort(colOrder.begin(),colOrder.end(),[&](int x,int y){return prefix[x]>prefix[y];});
        for(int j=1;j<7;j++)require(prefix[colOrder[j-1]]!=prefix[colOrder[j]],"repeated column");
        Axis rr{},cc{},target{},prev{},rf{},cg{};
        for(int i=0;i<8;i++)rr[rowOrder[i]]=i;
        for(int j=0;j<7;j++)cc[colOrder[j]]=j;
        int lastDegree=8,lastLex=128;
        for(int i=0;i<8;i++){
            int lex=0;
            for(int j=0;j<7;j++){
                int bit=(t[rowOrder[i]]>>colOrder[j])&1;
                lex=2*lex+bit;target[i]|=bit<<j;
                prev[i]|=((p[rowOrder[i]]>>colOrder[j])&1)<<j;
            }
            int d=weight(target[i]);
            if(d==lastDegree&&lex>=lastLex)return;
            lastDegree=d;lastLex=lex;rf[i]=rr[f[rowOrder[i]]];
        }
        Key key=encode(target,8);
        if(!local.insert(key).second)return;
        for(int j=0;j<7;j++)cg[j]=cc[g[colOrder[j]]];
        replay(8,7,target,prev,rf,cg);
        require(supplied[8][7].insert(key).second,"duplicate rectangle orbit");
    };
    permuteBlocks(permuteBlocks,0);
    require(!local.empty(),"empty rectangle orbit");
}

static void load(const char* name){
    ifstream in(name,ios::binary);require(in.is_open(),"cannot open certificates");
    auto axis=[&](int k){Axis a{};for(int i=0;i<k;i++){a[i]=in.get();require(a[i]>=0,"truncated record");}return a;};
    for(int m;(m=in.get())>=0;){
        int n=in.get();require(supported(m,n),"invalid dimensions");
        Axis t=axis(m),p=axis(m),f=axis(m),g=axis(n);
        replay(m,n,t,p,f,g);
        if(m==8&&n==7)expandRectangle(t,p,f,g);
        else require(supplied[m][n].insert(encode(t,m)).second,"duplicate certificate");
    }
    require(in.eof(),"input failure");
}
class Enumeration {
    int m,n,all;
    Axis row{},column{};vector<int> pool,order;
    // A tie at j means columns j and j+1 still have the same prefix.
    vector<vector<int>> prefixes;
    uint64_t cornerCount=0,fileCount=0;
    bool corner(){
        for(int a=0;a<m;a++)for(int b=0;b<m;b++){
            int yBit=row[a]&~row[b];
            if(weight(yBit)!=1)continue;
            int y=countr_zero(static_cast<unsigned>(yBit));
            for(int x=0;x<n;x++){
                if((row[a]&(1<<x))||(column[x]&~column[y])!=(1<<b))continue;
                Axis p=row,f{},g{};
                p[a]=(p[a]^yBit)|(1<<x);p[b]^=1<<x;
                for(int i=0;i<m;i++)f[i]=i==a?b:i;
                for(int j=0;j<n;j++)g[j]=j==x?y:j;
                replay(m,n,row,p,f,g);return true;
            }
        }
        return false;
    }
    void finish(){
        for(int j=0;j<n;j++){
            if(weight(column[j])<2||weight(column[j])==m)return;
            for(int k=0;k<n;k++)if(j!=k&&(column[j]&~column[k])==0)return;
        }
        if(supplied[m][n].erase(encode(row,m))){fileCount++;return;}
        if(!corner())throw runtime_error("uncovered target "+to_string(encode(row,m)));
        cornerCount++;
    }
    void visit(int level,int ties,int last){
        if(level==m){finish();return;}
        int forced=0,banned=0;
        // Only a final missing separation is forced; all column tests are repeated at a leaf.
        if(level==m-1){
            for(int j=0;j<n;j++)for(int k=0;k<n;k++)if(j!=k&&(column[j]&~column[k])==0){
                forced|=1<<j;banned|=1<<k;
            }
            if(forced&banned)return;
        }
        for(int v:prefixes[ties]){
            if(order[v]<=last||(v&forced)!=forced||(v&banned))continue;
            bool comparable=false;
            for(int i=0;i<level;i++)if((row[i]&v)==v||(row[i]&v)==row[i]){comparable=true;break;}
            if(comparable)continue;
            int newTies=0;
            for(int j=0;j<n-1;j++)
                if((ties&(1<<j))&&((v>>j&1)==(v>>(j+1)&1)))newTies|=1<<j;
            row[level]=v;
            for(int j=0;j<n;j++)if(v&(1<<j))column[j]|=1<<level;
            visit(level+1,newTies,order[v]);
            for(int j=0;j<n;j++)if(v&(1<<j))column[j]^=1<<level;
        }
    }
public:
    Enumeration(int height,int width):m(height),n(width),all((1<<width)-1),order(all+1),
                                      prefixes(1<<(width-1)){
        for(int v=1;v<all;v++)if(weight(v)>=2)pool.push_back(v);
        sort(pool.begin(),pool.end(),[&](int a,int b){
            if(weight(a)!=weight(b))return weight(a)>weight(b);
            for(int j=0;j<n;j++)if(((a^b)>>j)&1)return bool(a&(1<<j));
            return false;
        });
        for(size_t k=0;k<pool.size();k++)order[pool[k]]=static_cast<int>(k);
        for(size_t ties=0;ties<prefixes.size();ties++)for(int v:pool){
            bool allowed=true;
            for(int j=0;j<n-1;j++)if((ties&(1<<j))&&!(v&(1<<j))&&(v&(2<<j))){
                allowed=false;break;
            }
            if(allowed)prefixes[ties].push_back(v);
        }
    }
    void run(){
        visit(0,(1<<(n-1))-1,-1);
        require(supplied[m][n].empty(),"unused certificate");
        cout<<m<<"x"<<n<<" corner="<<cornerCount<<" explicit="<<fileCount<<endl;
    }
};
int main(int argc,char** argv){
    try{
        load(argc==2?argv[1]:"predecessors.bin");
        for(int m=2;m<=7;m++)for(int n=m;n<=7;n++)Enumeration(m,n).run();
        for(int n=2;n<=7;n++)Enumeration(8,n).run();
        cout<<"PASS"<<endl;
    }catch(const exception& e){cerr<<"REJECT: "<<e.what()<<endl;return 1;}
}
