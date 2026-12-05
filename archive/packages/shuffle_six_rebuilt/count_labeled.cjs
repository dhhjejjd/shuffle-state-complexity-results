/* Independent labeled antichain count, with no row symmetry pruning. */
const fs=require('node:fs'),path=require('node:path');
const later=[], separates=[];
for(let a=1;a<64;a++){
  let choices=0n, ordered=0, k=0;
  for(let b=a+1;b<64;b++) if((a&b)!==a && (a&b)!==b) choices|=1n<<BigInt(b);
  for(let i=0;i<6;i++) for(let j=0;j<6;j++) if(i!==j){
    if((a>>i&1)&&!(a>>j&1)) ordered|=1<<k;
    k++;
  }
  later[a]=choices;separates[a]=ordered;
}
const indices=new Map(Array.from({length:64},(_,i)=>[1n<<BigInt(i),i]));
const counts=Array(21).fill(0);
function visit(available,size,separated){
  if(size>=7 && separated===2**30-1) counts[size]++;
  while(available){
    const bit=available&-available, c=indices.get(bit);
    available^=bit;
    visit(available&later[c],size+1,separated|separates[c]);
  }
}
visit((1n<<64n)-2n,0,0);
fs.writeFileSync(path.join(__dirname,'labeled_counts.json'),JSON.stringify(counts));
console.log(counts);
