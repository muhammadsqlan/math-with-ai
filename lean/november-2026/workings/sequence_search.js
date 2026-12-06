// Search simple graphs by ordering individual edges, fixing the first matching by relabeling.
const [q,p,budget,seed0] = process.argv.slice(2).map(Number);
const n=2*q+1;
const edges=new Array(p), used=new Uint8Array(n*n);
let state=seed0>>>0, count=0, record=0;
function random(){state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296;}
function id(x,y){return Math.min(x,y)*n+Math.max(x,y);}
for(let i=0;i<q;i++){edges[i]=[2*i,2*i+1];used[id(...edges[i])]=1;}
const cap=Math.floor(p/q);
const deg=new Uint16Array(n).fill(1);deg[n-1]=0;
function visit(k,bye){
  count++;
  if(k>record)record=k;
  if(k===p)return true;
  if(count>=budget)return false;
  const [u,v]=edges[k-q];
  let opt=[u,v];
  if(k<2*q) opt=[u];
  else if(random()<0.5) opt.reverse();
  for(const x of opt){
    const key=id(x,bye);
    if(used[key]||deg[x]>=cap||deg[bye]>=cap)continue;
    let okay=true;
    for(let j=0;j<k+q-p;j++){
      const [a,b]=edges[j];
      if(a===x||a===bye||b===x||b===bye){okay=false;break;}
    }
    if(!okay)continue;
    edges[k]=[x,bye];
    used[key]=1; deg[x]++;deg[bye]++;
    if(visit(k+1,x===u?v:u))return true;
    used[key]=0; deg[x]--;deg[bye]--;
  }
  return false;
}
const found=visit(q,2*q);
console.log(JSON.stringify({q,p,budget,seed0,found,count,record}));
if(found){
  const path=require('node:path');const fs=require('node:fs');
  const output=path.join(__dirname,'sequence_'+q+'_'+p+'_'+seed0+'.json');
  fs.writeFileSync(output,JSON.stringify({q,p,colors:edges.map(e=>[e])}),{flag:'wx'});
}
