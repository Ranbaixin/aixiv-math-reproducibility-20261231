"use strict";
function oldMatrices(){
 const rows=[],perm=[]
 const lex=(p,m)=>{if(!m)perm.push(p);else for(let a=m;a;a&=a-1)lex(p.concat(31-Math.clz32(a&-a)),m^(a&-a))}
 lex([],31);
 const row=Array.from({length:5},(_,i)=>perm.filter(p=>p.every((x,k)=>(k===i)===(x===k))))
 function put(P){
  if(P.length===5){rows.push(P);return}
  for(let p of row[P.length])if(P.every(x=>p.every((v,i)=>x[i]!==v)))put(P.concat([p]))
 }
 put([])
 const rank=new Map(),idx=(a,b)=>rank.get((1<<a)|(1<<b))
 for(let j=31;j;j--)if((j&(j-1))&&!(j&(j-1)&((j&(j-1))-1)))rank.set(j,rank.size)
 if(perm.length!==120||rows.length!==48||rank.size!==10)throw Error("old coverage")
 let data=new Map(),profiles={}
 for(let Q of rows)for(let p of perm){
  let X=[]
  for(let i=0;i<5;i++)for(let j=0;j<5;j++)if(i!==j)X.push([i,j,Q[i][j]])
  const v=new Uint8Array(100)
  for(let [a,b,c]of X)for(let [i,j,k]of X)if(i>a&&j!==b&&k!==c)v[10*idx(a,i)+idx(p[b],p[j])]++
  let k=String.fromCharCode(...v)
  if(!data.has(k)){
   data.set(k,v)
   let t=v.reduce((s,x)=>s+Number(x===2),0)
   profiles[t]=(profiles[t]||0)+1
  }
 }
 return {vs:[...data.values()],size:data.size,profiles,rank:[...rank.keys()]}
}
"use strict";
function analyze(cert, target=63) {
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

check(cert.length===9412&&/^[01]+$/.test(cert),"certificate")
const maybe=Uint8Array.from(cert,v=>Number(v));
const n=boards.length;
const sortkey=p=>p.sort((i,j)=>i-j).join("-");
const conjugate=(a,g)=>lookup.get(sortkey(boards[a].map(t=>dot[dot[g][t]][inv[g]])));
const trans=boards.map(p=>lookup.get(sortkey(p.map(t=>inv[t]))));
check(trans.every((z,i)=>trans[z]===i),"inverse");
const marked=new Uint8Array(n),reps=[],sizes=[];
const may=new Uint8Array(L*L);
for(let x=0;x<L;++x)for(let y=0;y<L;++y)may[x*L+y]=maybe[which[order(x,y)]];
check(trip.every((m,i)=>m+trip[19-i]===63),"complement");
check(L===3560&&pair.length===9412&&allKeys.size===65520,"front coverage");
const bounds=seq(11).map(t=>Math.min(10,2*t,t+2));
const maxbad=hits=>hits.reduce((s,t)=>s+bounds[t],0);
const nr=new Uint8Array(10),nc=new Uint8Array(10);



// New test. A common relabelling of all old letters normalizes the first
// assignment. The third assignment has no effect on the projected score.
const old=oldMatrices(),vectors=new Map(),costs=new Uint8Array(1024*240),indices=new Uint16Array(57600);
check(old.size===5760&&old.rank.every((x,i)=>x+choose[i]===31),"old indexing");
let offset=0;
for(let v of old.vs)for(let i=0;i<100;i+=10){
 let a=v.slice(i,i+10),key=String.fromCharCode(...a)
 check(a.reduce((z,b)=>z+b)===10&&a.every(x=>x<=2),"line")
 if(!vectors.has(key)){
  const h=vectors.size;vectors.set(key,h)
  for(let m=1;m<1024;m++)costs[m*240+h]=costs[(m&(m-1))*240+h]+a[31-Math.clz32(m&-m)]
 }
 indices[offset++]=vectors.get(key)
}
check(vectors.size===240&&offset===57600,"old vectors")
const pop=seq(1024).map(pc)
const limit=100-target
check(limit>=0&&limit<=100,"threshold")
function oldCap(r){
 let a=r[0]*240,b=r[1]*240,c=r[2]*240,d=r[3]*240,e=r[4]*240,f=r[5]*240,g=r[6]*240,h=r[7]*240,l=r[8]*240,m=r[9]*240
 let upper=0
 for(let i=0;i<57600;i+=10){
   const v=costs[a+indices[i]]+costs[b+indices[i+1]]+costs[c+indices[i+2]]+
     costs[d+indices[i+3]]+costs[e+indices[i+4]]+costs[f+indices[i+5]]+
     costs[g+indices[i+6]]+costs[h+indices[i+7]]+costs[l+indices[i+8]]+costs[m+indices[i+9]]
   if(v>limit)return v
 }
 return upper
}
const near=new Uint16Array(10);
function project(x,y){
 const u=labels2[x],v=labels2[y];
 nr.fill(0);nc.fill(0);near.fill(0)
 for(let i=0;i<10;i++)for(let j=0;j<10;j++)if(may[L*u[i]+v[j]]){
  nr[i]++;nc[j]++;near[i]|=1<<j
 }
 const est=Math.min(maxbad(nr),maxbad(nc))
 if(est<=limit)return 0
 const cap=oldCap(near)
 check(cap<=est,"projection")
 return cap>limit?1:0
}

// Representation of each board after simultaneous conjugation.
const per=seq(720).map(z=>perm[z][0]-1),tmp=new Int32Array(5)
const addr=t=>((((t[0]*720+t[1])*720+t[2])*720+t[3])*720+t[4])
const tab=new Map(boards.map((p,i)=>[addr(p),i]))
check(tab.size===n,"number of boards")
const move=new Uint16Array(720*n),rename=new Uint16Array(720)
for(let g=0;g<720;g++){
 for(let i=0;i<720;i++)rename[i]=dot[dot[g][i]][inv[g]]
 for(let i=0;i<n;i++){
  let w=boards[i]
  for(let k=0;k<5;k++){
   let t=rename[w[k]]
   tmp[per[t]]=t
  }
  let v=tab.get(addr(tmp))
  check(v!=null,"conjugate")
  move[g*n+i]=v
 }
}
const toRep=new Uint32Array(n),cls=new Uint8Array(n),groups=[];
for(let x=0;x<n;x++)if(!marked[x]){
 let count=0,stab=[]
 for(let g=0;g<720;g++){
  let y=move[n*g+x]
  if(x===y)stab.push(g*n)
  if(marked[y]){check(cls[y]===reps.length,"class");continue}
  count++;marked[y]=1;cls[y]=reps.length;toRep[y]=inv[g]*n
  check(move[toRep[y]+y]===x,"transporter")
 }
 check(count*stab.length===720,"orbit")
 reps.push(x);sizes.push(count);groups.push(stab)
}
check(reps.length===40&&marked.every(x=>x),"number of types")
const projected=new Uint8Array(40*n),caps=new Uint32Array(101)
for(let i=0;i<40;i++)for(let y=0;y<n;y++){
 const c=project(reps[i],y)
 projected[i*n+y]=c
 caps[c]+=sizes[i]
}
const bound=(x,y)=>projected[cls[x]*n+move[toRep[x]+y]]
for(let x=0;x<n;x++)for(let y=x+1;y<n;y++)
 if(bound(x,y)!==bound(y,x))throw Error("asymmetric")

// Truncated capacity: 2 is possible only if the remaining pair
// of letters on the last axis can appear twice on disjoint sets.
const maxRow=new Uint8Array(59049),vrows=[...vectors.keys()].map(w=>Array.from(w,c=>c.charCodeAt(0)))
for(let k=1;k<59049;k++){
 let b=k
 for(let i=0;i<10;i++){near[9-i]=b%3;b=b/3|0}
 check(near.reduce((z,u)=>3*z+u,0)===k,'capacity order');
 let hi=0
 for(let v of vrows){
  let u=0
  for(let i=0;i<10;i++)u+=Math.min(v[i],near[i])
  hi=Math.max(hi,u)
 }
 maxRow[k]=hi
}
check(maxRow[parseInt("0000020200",3)]===4&&maxRow[parseInt("0020200000",3)]===3,"order regression")
const cap2=new Uint8Array(1024)
for(let a=1;a<1024;a++){
 cap2[a]=1
 for(let i=0;i<10;i++)if(a>>i&1)for(let j=i+1;j<10;j++)
  if((a>>j&1)&&((choose[i]|choose[j])===31))cap2[a]=2
}
const labelCut=new Uint16Array(n);
for(let j=0;j<n;j++)for(let v=0;v<10;v++){
 const S=trip[v]
 if(boards[j].every(g=>{
  let z=0
  for(let i=0;i<6;i++)if(S>>i&1)z|=1<<perm[g][i]
  return z===S||z+S===63&&!(z&S)
 }))labelCut[j]|=1<<v
}
check(labelCut.filter(Boolean).length===480&&labelCut.every(m=>!(m&(m-1))),"partition")
const bit=x=>31-Math.clz32(x&-x),back=new Uint32Array(1<<20)
for(let i=1;i<back.length;i++)back[i]=back[i&(i-1)]|1<<(19-bit(i))
const bits=new Uint16Array(n*400),data=new Uint32Array(n*200)
for(let j=0;j<n;j++)for(let r=0;r<10;r++){
 const [s,t,u]=pick[r],p=boards[j],a=img(p[s],p[t],p[u]);
 for(let i=0;i<20;i++){
  data[200*j+20*r+i]=a[i]
  for(let w=a[i];w;w&=w-1)bits[j*400+20*i+bit(w)]|=1<<r
 }
}

// For each pair of old coordinates (i,j), S lists pairs of
// required three-sets on the input and output of the third board.
const S=new Uint16Array(40000),off=new Uint16Array(101),D=new Uint32Array(20)
function build(x,y){
 let c=0
 for(let i=0;i<10;i++)for(let j=0;j<10;j++){
  D.fill(0)
  if(may[L*labels2[x][i]+labels2[y][j]]){
   for(let b=0;b<20;b++){
    const m=back[data[200*y+20*j+19-b]]
    for(let w=data[200*x+20*i+b];w;w&=w-1)D[19-bit(w)]|=m
   }
   for(let b=0;b<20;b++)for(let w=D[b];w;w&=w-1)S[c++]=20*b+bit(w)
  }
  off[10*i+j+1]=c
 }
}
const grid=new Uint16Array(100),C=new Uint32Array(10)
function scan(z){
 const base=z*400
 let hi=0,j=0
 C.fill(0)
 for(let u=0;u<10;u++){
  let line=0
  for(let v=0;v<10;v++,j++){
   const end=off[j+1]
   let w=0
   if(end!==off[j])for(let a=off[j];a<end&&w!==1023;a++)w|=bits[base+S[a]]
   else w=1023
   const f=1023^w,t=cap2[f]
   grid[j]=f
   line=3*line+t
   C[v]=C[v]*3+t
  }
  hi+=maxRow[line]
  if(hi+10*(9-u)<=limit)return 0
 }
 let hi2=0
 for(let u=0;u<10;u++)hi2+=maxRow[C[u]]
 return Math.min(hi,hi2)
}
function exchange(grid){
 const A=new Uint16Array(100),B=new Uint16Array(100)
 for(let i=0;i<10;i++)for(let j=0;j<10;j++)for(let w=grid[10*i+j];w;w&=w-1){
  let z=bit(w);A[10*i+z]|=1<<j;B[10*j+z]|=1<<i
 }
 return [grid,A,B]
}
function rowBound(mat){
 let h=0,k=0
 for(let i=0;i<10;i++){
  let w=0
  for(let j=0;j<10;j++)w=3*w+cap2[mat[k++]]
  h+=maxRow[w]
 }
 return h
}

const signature=new Uint8Array(1024*240*2)
for(let v=0;v<240;v++){
 let t=vrows[v]
 for(let k=1;k<1024;k++){
  let q=bit(k),s=k&(k-1);
  signature[240*k+v]=signature[240*s+v]+Number(t[q]>0)
  signature[240*(1024+k)+v]=signature[240*(1024+s)+v]+Number(t[q]===2)
 }
}
const a0=new Uint32Array(10),a1=new Uint32Array(10)
function legalCap(mat){
 let cut=0
 for(let j=0;j<10;j++){
  let s=0,t=0
  for(let k=0;k<10;k++){
   const v=mat[10*j+k]
   if(v)s|=1<<k
   if(cap2[v]===2)t|=1<<k
  }
  a0[j]=s*240;a1[j]=(1024+t)*240
 }
 for(let w=0;w<57600;w+=10){
  let c=0
  for(let j=0;j<10;j++){
   let h=indices[w+j];c+=signature[a0[j]+h]+signature[a1[j]+h]
  }
  if(c>limit)return true
 }
 return false
}
const rootType=new Uint8Array(n)
for(let i=0;i<n;i++)rootType[i]=Math.min(cls[i],cls[trans[i]])
const orderstats=[]
let total=0,split=0,pulled=0,left=0;const rows=[];
 const survive=new Uint32Array(101)
for(let i=0;i<40;i++){
 const x=reps[i],X=trans[x]
 if(i>cls[X])continue
 let before=total,zs=[]
 for(let z=0;z<n;z++)if(rootType[z]>=i&&bound(X,z))zs.push(z)
 let docs=0
 for(let y=0;y<n;y++){
  if(rootType[y]<i||!bound(x,y))continue
  if(groups[i].some(g=>move[g+y]<y))continue
  const gy=groups[i].filter(g=>move[g+y]===y)
  docs++
  let Y=trans[y],ready=false
  for(let z of zs){
    const Z=trans[z],d=bound(Y,Z)
    if(!d)continue
    if(gy.length>1&&gy.some(g=>move[g+z]<z))continue
    total++
    if(labelCut[x]&labelCut[y]&labelCut[z]){split++;continue}
    if(!ready){build(x,y);ready=true}
    let r=scan(z)
    if(r>limit){
     survive[r]++;pulled++
     let gs=exchange(grid),s=Math.min(r,rowBound(gs[1]),rowBound(gs[2]))
     let accept=s>limit&&gs.every(m=>legalCap(m));
     if(accept)left++
     rows.push([x,y,z,r,s,Number(accept)])
    }
  }
 }
 orderstats.push([x,docs,zs.length,total-before])
}
return {left,rows,split,pulled,survive:[...survive],reps,sizes,orderedPairs:caps[1],total,orderstats}
}
const fs=require('node:fs');
const front=JSON.parse(fs.readFileSync(__dirname+'/front-01.json','utf8'));
console.log(JSON.stringify(analyze(front.admit)))
