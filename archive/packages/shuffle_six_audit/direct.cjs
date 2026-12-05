/* Direct labeled coverage and strict replay; no solver or saved count table. */
const fs = require('node:fs');
const path = require('node:path');
const input = process.argv[2] || path.join(__dirname,'fold_certificates.jsonl');
function check(ok,message){if(!ok) throw Error(message);}
const maps=[];
function permutation(prefix){
  if(prefix.length<6){
    for(let i=0;i<6;i++) if(!prefix.includes(i)) permutation([...prefix,i]);
  }else{
    maps.push(Array.from({length:64},(_,c)=>1n<<BigInt(prefix.reduce(
      (s,r,i)=>s|(((c>>i)&1)<<r),0))));
  }
}
permutation([]);
const covered=new Set();
let representatives=0, isolated=0;
const validMask=c=>Number.isInteger(c)&&c>0&&c<64;
for(const line of fs.readFileSync(input,'utf8').trimEnd().split(/\r?\n/)){
  const {C,S,f,g}=JSON.parse(line), n=C.length;
  check(n>=7&&n<=20&&S.length===n&&f.length===6&&g.length===n,'dimension');
  check([...C,...S].every(validMask),'mask');
  check(f.every(i=>Number.isInteger(i)&&i>=0&&i<6)&&
        g.every(j=>Number.isInteger(j)&&j>=0&&j<n),'map');
  check(f.filter((x,i)=>x!==i).length===1,'non-elementary row map');
  const T=Array(n).fill(0), rowDegree=Array(6).fill(0);
  let cost=0, total=0;
  for(let j=0;j<n;j++) for(let i=0;i<6;i++){
    if(C[j]>>i&1){total++;rowDegree[i]++;}
    if(S[j]>>i&1){cost++;T[j]|=1<<f[i];T[g[j]]|=1<<i;}
  }
  check(T.every((c,j)=>c===C[j])&&cost<total,'transition or descent');
  check(S.reduce((a,b)=>a|b,0)===63,'empty predecessor row');
  if(rowDegree.some((d,i)=>d===1&&C.includes(1<<i))) isolated++;
  check(new Set(C).size===n,'duplicate column');
  const orbit=new Set(maps.map(image=>C.reduce((s,c)=>s|image[c],0n)));
  for(const key of orbit){check(!covered.has(key),'duplicate orbit');covered.add(key);}
  representatives++;
}
const labeled=covered.size;
const bit=Array.from({length:64},(_,c)=>1n<<BigInt(c));
const index=new Map(bit.map((b,c)=>[b,c]));
const compatible=bit.map((_,c)=>bit.reduce((s,b,d)=>
  d>c&&(c&d)!==c&&(c&d)!==d?s|b:s,0n));
const orderMask=bit.map((_,c)=>{
  let v=0,k=0;
  for(let i=0;i<6;i++)for(let j=0;j<6;j++)if(i!==j){
    if((c>>i&1)&&!(c>>j&1)) v|=1<<k;
    k++;
  }
  return v;
});
let matched=0;
function visit(family,allowed,n,orders){
  if(n>=7&&orders===2**30-1){
    check(covered.delete(family),'uncovered labeled target '+family);
    matched++;
  }
  while(allowed){
    const b=allowed & -allowed, c=index.get(b);
    allowed-=b;
    visit(family|b,allowed&compatible[c],n+1,orders|orderMask[c]);
  }
}
visit(0n,(1n<<64n)-2n,0,0);
check(!covered.size,'extraneous target');
console.log(JSON.stringify({representatives,isolated,labeled,matched,remaining:covered.size}));
