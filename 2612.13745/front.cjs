// Build the pair feasibility table for the search without a common partition.
// Use of orbits: materialize the full partition and check its coverage.
"use strict";
function search(progress=()=>{}, limit=Infinity) {
const check=(v,s)=>{if(!v)throw Error(s)}, results={};
const seq=n=>Array.from({length:n},(_,j)=>j);
const pc=x=>{let n=0;for(;x;x&=x-1)n++;return n};
const tag=p=>p.reduce((k,v)=>k*6+v,0);
const perm=[], code=new Map();
function extend(p,used){
 if(used===63){code.set(tag(p),perm.length);perm.push(p);return;}
 for(let v=0;v<=5;++v)if(!(used>>v&1))extend(p.concat(v),used|1<<v)
}
extend([],0);check(perm.length===720&&code.size===720,"S6");
const idx=p=>code.get(tag(p)), inv=perm.map(p=>idx(seq(6).map(i=>p.indexOf(i))));
const dot=perm.map(p=>Uint16Array.from(perm,q=>idx(q.map(v=>p[v]))));
const sets=n=>seq(1<<n).filter(m=>pc(m)===3), trip=sets(6), choose=sets(5);
const pick=choose.map(m=>seq(5).filter(i=>(m>>i)&1));
const keyABC=(a,b,c)=>a*518400+b*720+c;
const two=(a,b)=>Math.min(a,b)*720+Math.max(a,b);
const norm=(a,b,c)=>{
 const u=dot[inv[a]],v=dot[inv[b]],w=dot[inv[c]];
 return Math.min(two(u[b],u[c]),two(v[c],v[a]),two(w[a],w[b]));
};
const edge=perm.map(p=>p.map((v,i)=>2**(6*i+v)).reduce((u,v)=>u+v));
const ht=edge.map(v=>Math.floor(v/2**18)),lt=edge.map(v=>v&262143);
const boards=[],lookup=new Map(),der=seq(720).filter(i=>perm[i].every((v,j)=>j!==v));
function lay(p,hi,lo){
 if(p.length===5){
  check(pc(hi)===15&&pc(lo)===15,"partition");lookup.set(p.join("-"),boards.length);
  boards.push(p);return
 }
 for(let i of der)if(perm[i][0]===p.length+1&&!(ht[i]&hi)&&!(lt[i]&lo))
  lay(p.concat(i),ht[i]|hi,lt[i]|lo);
}
lay([],0,0);check(boards.length===9408&&lookup.size===9408,"boards")
const allKeys=new Set(),norms=new Set();
const labels=boards.map(p=>pick.map(([i,j,k])=>{
 const a=p[i],b=p[j],c=p[k],z=norm(a,b,c);
 allKeys.add(keyABC(a,b,c));norms.add(z);return z;
}));
const keys=Array.from(norms).sort((i,j)=>i-j),L=keys.length;
const ids=new Int32Array(518400).fill(-1);keys.forEach((k,i)=>ids[k]=i);
const labels2=labels.map(p=>p.map(y=>ids[y]));
const act=keys.map(k=>{
 const u=dot[Math.floor(k/720)],v=dot[k%720];
 return Uint16Array.from(seq(720),t=>{
   const j=ids[norm(t,u[t],v[t])];check(j>=0,"closed under input");return j
 })
});
const order=(a,b)=>a<b?a*L+b:b*L+a;
const which=new Int16Array(L*L).fill(-1),pair=[];
let cover=0;
for(let a=0;a<L;a++)for(let b=a;b<L;b++)if(which[order(a,b)]<0){
 let rep=pair.length;check(rep<32767,"size");
 for(let t=0;t<720;++t){
  const key=order(act[a][t],act[b][t]);
  if(which[key]<0){cover++;which[key]=rep}
  check(which[key]===rep,"overlap");
 }
 pair.push([a,b]);
}
check(cover*2===L*(L+1),"pair orbit");
const id3=new Int8Array(64).fill(-1);trip.forEach((m,i)=>id3[m]=i);
const img=(a,b,c)=>{
 const p=perm[a],q=perm[b],r=perm[c],z=new Int32Array(20);
 for(let x=0;x<6;x++)for(let y=0;y<6;y++)if(x!==y)
  for(let w=0;w<6;w++)if(x!==w&&y!==w){
   const t=id3[(1<<p[x])|(1<<q[y])|(1<<r[w])];
   if(t>=0)z[id3[(1<<x)|(1<<y)|(1<<w)]]|=1<<t;
  }
 check(z.every(v=>v>0),"image");return z
};
const mats=keys.map(k=>img(0,Math.floor(k/720),k%720));
const logbit=x=>31-Math.clz32(x&-x);
const flip=new Uint32Array(1<<20);
for(let i=1;i<flip.length;i++)flip[i]=flip[i&(i-1)]|1<<(19-logbit(i));
function demand(A,B,out=new Uint32Array(20)){
 out.fill(0);
 for(let s=0;s<20;++s)for(let m=A[s];m;m&=m-1)out[19-logbit(m)]|=flip[B[19-s]];
 return out
}
Object.assign(results,{boards:boards.length,triples:allKeys.size,normalized:L,pairClasses:pair.length,pairCoverage:cover});
progress({...results});

// The third family is allowed to use any disjoint permutations.
// Fix its first permutation and branch on rows of the second. Exact
// feasibility for the last permutation uses a perfect matching test.
const yes=new Uint8Array(1<<18);
for(let i=0;i<yes.length;i++)yes[i]=!!((i&63)&&(i&4032)&&(i&258048));
const okLo=new Int32Array(36*36),okHi=new Int32Array(36*36);
const bucket=seq(400).map(()=>[]);
for(let i=0;i<36;i++)for(let j=0;j<36;j++){
 let x=Math.floor(i/6),y=Math.floor(j/6),a=i%6,b=j%6;
 if(x===y||a===b)continue;
 for(let z=0;z<6;z++)if(z!==x&&z!==y)
  for(let c=0;c<6;c++)if(c!==a&&c!==b){
   let s=id3[(1<<x)|(1<<y)|(1<<z)],t=id3[(1<<a)|(1<<b)|(1<<c)];
   bucket[20*s+t].push((36*i+j)*36+6*z+c)
  }
}
check(bucket.every(b=>b.length===36),"entries");
const first=perm.filter(p=>p[0]<4);
const optLo=new Int32Array(36),optHi=new Int32Array(36);
const R=new Int8Array(6),Q=new Int8Array(6);
function match(i,used,lo,hi){
 if(i===6)return true;
 let unused=lo&63&~used;
 while(unused){
  const v=unused&-unused;unused-=v;
  R[i]=logbit(v);
  if(match(i+1,used|v,(lo>>6)|((hi&63)<<12),hi>>6))return true;
 }
 return false;
}
function dfs(i,used,lo,hi,p){
 if(i===6)return match(0,0,lo,hi);
 let free=63&~(used|1<<p[i]);
 if(!i)free&=62<<p[0]&31;
 for(;free;free&=free-1){
  const v=logbit(free),slot=6*i+v;
  let l=lo&optLo[slot],h=hi&optHi[slot];
  if(!i)l&=262080|(62<<v&63);
  if(!yes[l]||!yes[h])continue;
  Q[i]=v;
  if(dfs(i+1,used|1<<v,l,h,p))return true
 }
 return false
}
function possible(F){
 okLo.fill(262143);okHi.fill(262143);
 for(let u=0;u<20;++u)for(let m=F[u];m;m&=m-1){
  const edges=bucket[20*u+logbit(m)];
  for(let k=0;k<36;k++){
   const pos=edges[k],slot=(pos/36)|0,e=pos%36;
   if(e<18)okLo[slot]&=~(1<<e);else okHi[slot]&=~(1<<(e-18));
  }
 }
 for(let p of first){
  let lo=262143,hi=262143;
  for(let i=0;i<6;i++){
   let v=1<<(6*(i%3)+p[i]);if(i<3)lo^=v;else hi^=v;
  }
  for(let e=0;e<36;e++){
   let l=lo,h=hi;
   if(e<18)l&=~(1<<e);else h&=~(1<<(e-18));
   for(let x=0;x<6;x++){const j=e*36+x*6+p[x];l&=okLo[j];h&=okHi[j]}
   optLo[e]=l;optHi[e]=h
  }
  if(dfs(0,0,lo,hi,p)){
   check(p[0]<Q[0]&&Q[0]<R[0],"order");
   check(pc([...Q].reduce((m,b)=>m|1<<b,0))===6&&pc([...R].reduce((m,b)=>m|1<<b,0))===6,"perm");
   check(p.every((v,i)=>v!==Q[i]&&v!==R[i]&&Q[i]!==R[i]),"overlap");
   let a=idx(p),b=idx(Q),c=idx(R);
   check(img(a,b,c).every((v,i)=>!(v&F[i])),"failed witness");
   return true;
  }
 }
 return false
}
check(!possible(new Uint32Array(20).fill(1048575))&&possible(new Uint32Array(20)),"extremes");

const obstruction=pair.map(([x,y])=>Number(possible(demand(mats[x],mats[y]))))
check(obstruction.reduce((s,n)=>s+n)===1495,"number of possible failures");
return {statistics:results,admit:obstruction.join('')}
}
console.log(JSON.stringify(search()))
