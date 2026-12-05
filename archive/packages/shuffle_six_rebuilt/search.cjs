/* Find one-letter predecessors. Each column independently chooses a destination.
   For each row map we encode target coverage as positive finite-domain clauses. */
const fs = require('node:fs');
const path = require('node:path');
const colsList = JSON.parse(fs.readFileSync(path.join(__dirname,'cores.json')));
const out = fs.openSync(path.join(__dirname,'certificates.jsonl'),'w');
const bits = x => { const a=[]; while(x){const b=x&-x; a.push(31-Math.clz32(b)); x-=b;} return a; };
const rowBits = Array.from({length:64},(_,i)=>bits(i));
const maps=[];
for(let v=0;v<46656;v++){
  let t=v; const f=[];
  for(let i=0;i<6;i++){f.push(t%6);t=Math.floor(t/6);}
  const moved=f.filter((a,i)=>a!==i).length;
  if(moved) maps.push({f,score:moved + (6-new Set(f).size)*0.3});
}
maps.sort((a,b)=>a.score-b.score);
function search(C,f,budget){
  const n=C.length;
  const pre=C.map(c=>f.reduce((mask,r,i)=>mask|(((c>>r)&1)<<i),0));
  const P=pre.map(m=>C.map(c=>m&c));
  const dom=P.map(row=>row.reduce((mask,c,k)=>mask|(c?1<<k:0),0));
  if(dom.includes(0)) return;
  const clauses=[];
  function add(masks){
    const opts=[];
    for(let j=0;j<n;j++){
      const mask=masks[j]&dom[j];
      if(mask===dom[j]) return true;
      if(mask) opts.push([j,mask]);
    }
    clauses.push(opts);
    return opts.length>0;
  }
  for(let j=0;j<n;j++) for(const r of rowBits[C[j]]){
    const masks=new Int32Array(n);
    for(let i=0;i<n;i++) if(P[i][j]>>r&1) masks[i]|=1<<j;
    for(let k=0;k<n;k++) if(rowBits[P[j][k]].some(s=>f[s]===r)) masks[j]|=1<<k;
    if(!add(masks)) return;
  }
  for(let r=0;r<6;r++){
    if(!add(P.map(row=>row.reduce((s,m,k)=>s|((m>>r&1)<<k),0)))) return;
  }
  function finish(D){
    const g=D.map(m=>31-Math.clz32(m&-m));
    const S=g.map((k,j)=>P[j][k]);
    const size=a=>a.reduce((s,c)=>s+rowBits[c].length,0);
    function valid(){
      if(S.includes(0)||S.reduce((a,b)=>a|b,0)!==63||size(S)>=size(C)) return false;
      const T=C.map(()=>0);
      S.forEach((m,j)=>{T[g[j]]|=m;for(const i of rowBits[m]) T[j]|=1<<f[i];});
      return T.every((m,j)=>m===C[j]);
    }
    if(valid()) return {C,S,f,g};
    for(let j=0;j<n;j++) for(const r of rowBits[S[j]]){
      S[j]^=1<<r;
      if(valid()) return {C,S,f,g};
      S[j]^=1<<r;
    }
  }
  function solve(D){
    if(--budget<0) return;
    let best=null, count=Infinity;
    for(const clause of clauses){
      let satisfied=false;const choices=[];
      for(const [j,m] of clause){
        const a=D[j]&m;
        if(a===D[j]){satisfied=true;break;}
        if(a) choices.push([j,a]);
      }
      if(satisfied) continue;
      if(!choices.length) return;
      if(choices.length<count){best=choices;count=choices.length;}
    }
    if(!best) return finish(D);
    for(const [j,a] of best){
      const next=D.slice();next[j]=a;
      const sol=solve(next);if(sol) return sol;
      if(budget<0) return;
    }
  }
  return solve(dom);
}
let failed=0;
for(const C of colsList){
  let cert;
  for(const {f} of maps.slice(0,Number(process.argv[2]||150))){
    cert=search(C,f,150);
    if(cert) break;
  }
  if(cert) fs.writeSync(out,JSON.stringify(cert)+'\n'); else failed++;
}
fs.closeSync(out);
console.log({total:colsList.length,failed});
