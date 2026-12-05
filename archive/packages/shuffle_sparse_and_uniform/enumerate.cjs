/* Enumerate seven distinct equicardinal columns modulo row and column names. */
const fs=require('node:fs'), path=require('node:path');
const pop=x=>x?1+pop(x&(x-1)):0;
function* perms(p=[]){if(p.length===7){yield p;return;}
 for(let i=0;i<7;i++)if(!p.includes(i))yield* perms([...p,i]);}
const ps=[...perms()];
const choose=Array.from({length:36},()=>Array(8).fill(0));
for(let i=0;i<=35;i++){choose[i][0]=1;for(let j=1;j<=Math.min(i,7);j++)
  choose[i][j]=(choose[i-1][j]||0)+choose[i-1][j-1];}
const reps=[];
for(let d=1;d<=3;d++){
 const cols=Array.from({length:128},(_,i)=>i).filter(x=>pop(x)===d);
 const maps=ps.map(p=>cols.map(c=>cols.indexOf(p.reduce((s,j,i)=>s|((c>>i&1)<<j),0))));
 const seen=new Uint8Array(choose[cols.length][7]);
 let count=0, labeled=0;
 function visit(a,start){
  if(a.length<7){
   for(let j=start;j<=cols.length-7+a.length;j++){a.push(j);visit(a,j+1);a.pop();}
   return;
  }
  if(seen[a.reduce((s,x,i)=>s+choose[x][i+1],0)]) return;
  let weight=0;
  for(const mp of maps){
   const t=a.map(i=>mp[i]).sort((x,y)=>x-y);
   const rank=t.reduce((s,x,i)=>s+choose[x][i+1],0);
   if(!seen[rank]){seen[rank]=1;weight++;}
  }
  const c=a.map(i=>cols[i]);
  reps.push(c,c.map(x=>127^x));
  count++;labeled+=weight;
 }
 visit([],0);
 if(labeled!==seen.length)throw Error('coverage');
 console.log(d,count,labeled);
}
fs.writeFileSync(path.join(__dirname,'targets.json'),JSON.stringify(reps));
