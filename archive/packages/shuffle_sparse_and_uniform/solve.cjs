const fs=require('node:fs'),path=require('node:path');
const targets=JSON.parse(fs.readFileSync(path.join(__dirname,'targets.json')));
const id=[0,1,2,3,4,5,6], bits=Array.from({length:128},(_,c)=>id.filter(i=>c>>i&1));
const size=R=>R.reduce((n,v)=>n+bits[v].length,0);
const transpose=R=>id.map(j=>R.reduce((v,c,i)=>v|((c>>j&1)<<i),0));
const maps=[], buckets=Array.from({length:16384},()=>[]);
function generate(g,m){
 if(g.length<7){for(let j=0;j<7;j++)if(j===g.length||m<3)generate([...g,j],m+(j!==g.length));return;}
 const im=new Uint8Array(128),local=new Int16Array(128),inv=new Uint8Array(128);
 for(let t=0;t<128;t++){
  for(const r of bits[t])im[t]|=1<<g[r];
  for(const r of id)if(t>>g[r]&1)inv[t]|=1<<r;
  const p=t&inv[t];local[t]=((p|im[p])===t)?p:-1;
 }
 maps.push({g,im,local,inv,m});
}
generate([],0);maps.sort((a,b)=>a.m-b.m);
for(const x of maps)for(let B=1;B<128;B++)buckets[B*128+x.im[B]].push(x);
const active=R=>R.reduce((v,c,i)=>v|(Number(c!==0)<<i),0);
const union=R=>R.reduce((x,y)=>x|y,0);
function valid(P,r,c){return !!(P[r]&&(union(P)>>c&1));}
function base(P){return active(P)!==127||union(P)!==127;}
function unflip(P,f,g,flip){return flip?{P:transpose(P),f:g,g:f}:{P,f,g};}
function* drop(T,r,c,flip){
 for(const b of id)if(b!==r)for(const a of id)if(a!==b){
  // Source row a is exactly target b; source b is absent.
  for(const x of buckets[T[b]*128+T[a]]){
   if(id.some(i=>i!==a&&i!==b&&x.local[T[i]]<0))continue;
   const P=T.map(t=>x.local[t]);
   P[a]=T[b];P[b]=0;
   if(!valid(P,r,c))continue;
   const f=id.slice();f[a]=b;
   yield unflip(P,f,x.g,flip);return;
  }
 }
}
function* smaller(T,r,c,flip){
 const total=size(T);
 for(const x of maps){
  const fails=id.filter(i=>x.local[T[i]]<0);
  if(fails.length>2)continue;
  for(const a of id)for(const b of id)if(a!==b&&fails.every(i=>i===a||i===b)){
   const A=T[b]&x.inv[T[a]],B=T[b]&x.inv[T[b]];
   if(x.im[A]!==T[a]||(A|B|x.im[B])!==T[b])continue;
   const P=T.map(t=>x.local[t]);P[a]=A;P[b]=B;
   if(size(P)>=total||!valid(P,r,c))continue;
   const f=id.slice();f[a]=b;
   yield unflip(P,f,x.g,flip);
  }
 }
}
function find(T,r,c,depth){
 if(base(T))return [];
 const U=transpose(T);
 for(const gen of [drop(T,r,c,false),drop(U,c,r,true)]){
  const step=gen.next();if(!step.done)return [step.value];
 }
 if(!depth)return null;
 for(const gen of [smaller(T,r,c,false),smaller(U,c,r,true)]){
  let tries=0;
  for(const s of gen){
   if(++tries>12)break;
   const sub=find(s.P,r,c,depth-1);if(sub)return [s,...sub];
  }
 }
 return null;
}
const out=fs.openSync(path.join(__dirname,'paths.jsonl'),'w');
let fail=0,done=0,maxdepth=0;
for(const cols of targets){
 const T=transpose(cols), paths=[], cover=id.map(()=>0);
 if(!base(T)){
  for(const r of id)for(const c of id){
   if(cover[r]>>c&1)continue;
   const w=find(T,r,c,Number(process.argv[2]||1));if(!w)continue;
   const P=w.at(-1).P;for(const i of id)if(P[i])cover[i]|=union(P);
   paths.push(w);maxdepth=Math.max(maxdepth,w.length);
  }
  if(cover.some(x=>x!==127))fail++;
 }
 fs.writeSync(out,JSON.stringify({T,paths})+'\n');done++;
 if(done%500===0)console.log({done,fail,maxdepth});
}
fs.closeSync(out);console.log({done,fail,maxdepth});
