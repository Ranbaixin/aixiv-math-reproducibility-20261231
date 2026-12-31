"use strict";
// Alternate test, implementation based on the double-coset front end.
// The primary result file is consulted only after generating the census.
const construct = ()=>{
function permutations(seq) {
 if(!seq.length)return [[]]
 return seq.flatMap((v,i)=>permutations(seq.filter((_,k)=>i!==k)).map(p=>[v,...p]))
}
let range=n=>Array.from({length:n},(_,i)=>i),P=permutations(range(6)),id=P[0],str=p=>p.join(''),S=P.map(str),ord=Object.fromEntries(S.map((s,i)=>[s,i])),inv=P.map(p=>ord[str(id.map(i=>p.indexOf(i)))]),mult=P.map(p=>Uint16Array.from(P.map(q=>ord[str(q.map(i=>p[i]))]))),dis=(a,b)=>a.every((v,i)=>b[i]!==v),der=P.map((p,i)=>dis(id,p)?i:0).filter(Boolean),conf=P.map((p,i)=>der.filter(j=>dis(P[j],p)))
let subsets=range(64).filter(i=>i.toString(2).split('1').length==4),pos=Object.fromEntries(subsets.map((s,i)=>[s,i])),ind=subsets.map(b=>id.filter(k=>b&1<<k)),perm=P.map(p=>Uint8Array.from(ind.map(a=>pos[a.reduce((t,i)=>t|1<<p[i],0)])))
let types=[],byKey=new Map();
for(let a of der) for(let b of conf[a]){
 if(a>=b||byKey.has(720*a+b))continue
 let n=types.length,group=[0,a,b],sz=0
 for(let g of group)for(let y=0;y<720;y++){
 let x=mult[y][inv[g]],u=group.filter(t=>t!==g).map(t=>mult[mult[x][t]][inv[y]]).sort((x,y)=>x-y),k=u[0]*720+u[1]
 if(byKey.has(k)){if(byKey.get(k)!==n)throw Error('collision');continue}
 byKey.set(k,n);sz++;
 }
 types.push({n,a,b,sz,sig:group.map(j=>S[j])})
}
let tri=permutations([0,1,2])
function mat(a,b){
 let m=ind.map(t=>{let z=0;for(let w of tri){let v=(1<<t[w[0]])|(1<<P[a][t[w[1]]])|(1<<P[b][t[w[2]]]);if(pos[v]!=null)z|=1<<pos[v]}return z})
 return m
}
let pop=x=>{let v=x>>>0,k=0;while(v){k++;v=(v-1)&v}return k}, trans=A=>A.map((_,i)=>A.reduce((m,s,j)=>m|(((s>>i)&1)<<j),0)),cycle=j=>{let r=[],u=new Set();for(let i of id){if(u.has(i))continue;let t=i,k=0;while(!u.has(t)){u.add(t);t=P[j][t];k++}r.push(k)}return r.sort().join("")},sig=(a,b)=>[cycle(a),cycle(b),cycle(mult[inv[a]][b])].sort().join("/")
for(let t of types){let m=mat(t.a,t.b);t.m=m;t.e=m.map(pop).reduce((s,i)=>s+i);t.sort=sig(t.a,t.b);t.d=m.map(pop).sort().join('');t.id=byKey.get(Math.min(inv[t.a],inv[t.b])*720+Math.max(inv[t.a],inv[t.b]))}
return {P,S,ord,inv,mult,conf,der,subsets,ind,pos,perm,types,byKey,range,mat,pop,trans,sig}
}
const folding = (a)=>{
const {P,S,ord,inv,mult,conf,der,subsets,ind,pos,perm,types,byKey,range,mat,pop,trans,sig}=a
let id=r=>range(r),bits=v=>{let a=[];while(v){let b=v&-v;a.push(31-Math.clz32(b));v=(v&(v-1))>>>0}return a},flip=v=>bits(v).reduce((t,i)=>t|1<<(19-i),0);
for(let t of types){
 let group=[0,t.a,t.b],Gs=new Map()
 for(let g of group)for(let y=0;y<720;y++){
 let x=mult[y][inv[g]],u=group.filter(t=>t!==g).map(t=>mult[mult[x][t]][inv[y]]).sort((x,y)=>x-y)
 if(u[0]==t.a&&u[1]==t.b)Gs.set(y,x)
 }
 t.g=[...Gs.keys()]
 let seen=new Set(),reps=[]
 for(let x of id(720)){if(!seen.has(x)){reps.push(x);for(let g of t.g)seen.add(mult[x][g])}}
 t.reps=reps
 t.rev=t.m.map(flip)
 t.mdays=t.m.map(bits)
 t.group=Gs
}
function doub(x,y){
 let ts=types[x].g, r=types[y].g,u=new Set(),pairs=[]
 for(let p=0;p<720;p++){if(u.has(p))continue;pairs.push(p);for(let a of ts)for(let b of r)u.add(mult[mult[b][p]][a])}
 return pairs
}
function forbid(x,y,p){
 let F=new Uint32Array(20),A=types[x].mdays, B=types[y].rev,M=perm[p]
 for(let u=0;u<20;u++){
 let mask=B[M[19-u]]
 for(let w of A[u])F[19-w]|=mask
 }
 return F
}
let distinct=[...new Set(types.flatMap(t=>t.m))],ad=new Map(distinct.map((x,i)=>[x,i]))
for(let t of types){
 t.ri=t.m.map(r=>ad.get(r))
 t.ind=t.reps.map(p=>{let invp=perm[inv[p]];return Uint16Array.from(range(20).map(i=>t.ri[invp[i]]))})
}
const N=23
let block=new Uint32Array(N*400);
for(let x=0;x<20;x++)for(let g=0;g<720;g++){
 let y=perm[g][x];block[N*(20*y+x)+(g>>5)]|=1<<(g&31)
}
let combs=new Map()
function build(v){
 if(combs.has(v))return combs.get(v)
 if(combs.size>=1150)combs.clear()
 let masks=new Uint32Array(20*N),z=new Uint32Array(N*distinct.length)
 for(let j of bits(v))for(let i=0;i<20*N;i++)masks[i]|=block[20*N*j+i]
 for(let i=0;i<distinct.length;i++){
 let seq=bits(distinct[i]),k=N*i;z.fill(0xffffffff,k,k+N);z[k+N-1]=65535
 for(let l of seq)for(let h=0;h<N;h++)z[k+h]&=~masks[l*N+h]
 }
 combs.set(v,z);return z
}
let M=new Uint32Array(N)
function solve(F,ids,all=false){
 let order=Array.from(F.keys()).sort((x,y)=>pop(F[y])-pop(F[x])),data=order.map(j=>build(F[j]))
 let r=[]
 for(let t of ids.map(i=>types[i])){
   for(let j=0;j<t.ind.length;j++){
    let vals=t.ind[j],z=data[0],k=N*vals[order[0]],nz=0
    for(let n=0;n<N;n++)nz|=M[n]=z[k+n]
    for(let i=1;i<20&&nz;i++){
     k=N*vals[order[i]];z=data[i];nz=0
     for(let n=0;n<N;n++)nz|=M[n]&=z[k+n]
    }
    if(nz){
     for(let n=0;n<N;n++)if(M[n])for(let b of bits(M[n])){r.push([t.n,t.reps[j],n*32+b]);if(!all)return r}
    }
   }
 }
 return r
}
function test(x,y,ids=range(types.length),all=false){
 let pairs=doub(x,y),neg=[]
 for(let p of pairs){let f=forbid(x,y,p),ans=solve(f,ids,all)
 if(ans.length)neg.push([p,ans])
 }
 return [pairs.length,neg]
}
return {types,doub,forbid,solve,distinct,range,test}
}
const A = construct();
const reduce = () => folding(A)
const d = reduce();
const pairTable=[];
let orientations=0;
for(let x=0;x<16;x++){
 let z=[];
 for(let y=0;y<16;y++){
  if(y<x){z.push(pairTable[y][x]);continue;}
  const [n,h]=d.test(x,y);orientations+=n;
  z.push([n,h.map(v=>v[0])]);
 }
 pairTable.push(z);
}
const quints = (a=A)=>{
const {P,S,inv,mult,perm,types}=a
let range=n=>Array.from({length:n},(_,i)=>i),der=P.map((p,i)=>p.every((v,j)=>v!==j)?i:0).filter(Boolean),dis=(a,b)=>P[a].every((v,i)=>P[b][i]!==v),Qu=[], Five=[], d=[]
function go(prefix,avail){
 if(prefix.length===5){Qu.push(prefix);return}
 for(let i=0;i<avail.length;i++){
  let k=avail[i]
  go([...prefix,k],avail.slice(i+1).filter(y=>dis(k,y)))
 }
}
go([],der)
let maps=new Map(Qu.map((t,i)=>[t.join("."),i])),seen=new Set()
for(let i=0;i<Qu.length;i++){if(seen.has(i))continue
 let a=Qu[i],g=0
 for(let p=0;p<720;p++){
 let w=a.map(k=>mult[mult[p][k]][inv[p]]).sort((x,y)=>x-y);let j=maps.get(w.join("."))
 if(j===undefined)throw Error()
 seen.add(j);if(i===j)g++
 }
 Five.push({i,a,g})
}
let norm=new Map()
for(let t of types)for(let g of [0,t.a,t.b])for(let y=0;y<720;y++){
 let x=mult[g][y],u=[0,t.a,t.b].map(q=>mult[mult[inv[x]][q]][y]).sort((x,y)=>x-y),k=u[1]*720+u[2]
 if(norm.has(k)&&norm.get(k).type!==t.n)throw Error("type")
 norm.set(k,{type:t.n,iso:y})
}
function which(arr){
 let a=arr.slice(1).map(x=>mult[inv[arr[0]]][x]).sort((a,b)=>a-b)
 let t=norm.get(a[0]*720+a[1])
 if(!t)throw Error('type')
 return t
}
let triples=range(32).filter(x=>x.toString(2).split('1').length==4).map(t=>range(5).filter(k=>t&(1<<k)))
const inds=Qu.map(q=>triples.map(tri=>which(tri.map(i=>q[i]))))
for(let t of Five)t.kind=inds[t.i].map(z=>z.type).sort((a,b)=>a-b)
return {Qu,Five,inds,which,norm,triples}
}
const fast = (fix=A)=>{
let q=quints(fix),d=reduce(fix),pairs=pairTable
let {mult,inv}=fix,table=new Uint8Array(16*16*720)
for(let x=0;x<16;x++)for(let y=x;y<16;y++){
 let count=d.doub(x,y).length;if(count!==pairs[x][y][0])throw Error()
 for(let p of pairs[x][y][1])for(let g of d.types[x].g)for(let h of d.types[y].g){
 let n=mult[mult[h][p]][g]
 table[(x*16+y)*720+n]=table[(y*16+x)*720+inv[n]]=1
 }
}
const bad=(x,y)=>table[(x.type*16+y.type)*720+mult[y.iso][inv[x.iso]]]
return {bad,q,d,table}
}

function oldFive(){
 const range=n=>Array.from({length:n},(_,i)=>i),E=range(5)
 const p5=[],latin=[],letters=[],palette=range(32).filter(x=>x.toString(2).split('1').length===3).reverse()
 function place(p){
  if(p.length===5)p5.push(p)
  else for(let i of E)if(!p.includes(i))place(p.concat(i))
 }
 place([])
 const pair=(j,k)=>palette.indexOf(1<<j|1<<k)
 const rank=p5.map(p=>palette.map(k=>{
  let [u,v]=E.filter(i=>(1<<i)&k)
  return pair(p[u],p[v])
 }))
 const R=range(25).map(i=>i%6===0?i/6:-1),used=new Int16Array(5),col=new Int16Array(5)
 const open=range(25).filter(i=>R[i]<0)
 for(let i of E)col[i]=used[i]=1<<i
 function fill(k){
  if(k===20){
   let a=[]
   for(let x of open)for(let y of open){
    let i=Math.floor(x/5),j=Math.floor(y/5)
    if(i<j&&x%5!==y%5&&R[x]!==R[y])a.push([pair(i,j),pair(x%5,y%5),pair(R[x],R[y])])
   }
   if(a.length!==100)throw Error('pairs')
   letters.push(a);latin.push(R.join(''));return
  }
  let pos=open[k],i=Math.floor(pos/5),j=pos%5
  for(let v of E)if(!((used[i]|col[j])>>v&1)){
    R[pos]=v
    used[i]^=1<<v;col[j]^=1<<v
    fill(k+1)
    used[i]^=1<<v;col[j]^=1<<v
  }
 }
 fill(0)
 if(letters.length!==48||rank.length!==120)throw Error('old')
 let ids=new Map(),C=[],D=[],k=0
 for(let a of letters)for(let p of rank){
  let u=new Uint16Array(10),v=new Uint16Array(10)
  for(let [x,y] of a){
   const b=1<<p[y]
   if(u[x]&b)v[x]|=b
   u[x]|=b
  }
  for(let i=0;i<10;i++){
   let h=u[i]*1024+v[i]
   if(!ids.has(h)){
    ids.set(h,k++)
    let w=new Uint8Array(1024)
    for(let j=1;j<1024;j++){
     let b=j&-j
     w[j]=w[j-b]+Number(!!(u[i]&b))+Number(!!(v[i]&b))
    }
    if(w[1023]!==10)throw Error('line')
    D.push(w)
   }
   C.push(ids.get(h))
  }
 }
 let max=new Uint8Array(1024)
 for(let a of D)for(let i=0;i<1024;i++)max[i]=Math.max(max[i],a[i])
 let table=Uint16Array.from(C)
 function optimistic(a,threshold){
  let m=0
  for(let i=0;i<10;i++)m+=max[a[i]]
  if(m<threshold)return false
  for(let i=0;i<table.length;i+=10){
    let sum=0
    for(let j=0;j<10;j++)sum+=D[table[i+j]][a[j]]
    if(sum>=threshold)return true
  }
  return false
 }
 return {letters,p5,rank,latin,palette,max,optimistic}
}
function relations(fixed,lower){
 const {q,d,table,bad}=fast(fixed),L=oldFive()
 const {mult,inv,P,perm,pop}=fixed,qu=q.Qu,n=qu.length
 const cls=[],back=[],sizes=[],stabilizers=[]
 const code=t=>t.reduce((h,x)=>h*720+x,0)
 const indexed=new Map(qu.map((a,i)=>[code(a),i]))
 const order=(a,b)=>a-b
 const coords=(arr)=>indexed.get(code(arr.sort(order)))
 const swap=qu.map(v=>coords(v.map(x=>inv[x])))
 if(n!==9408||indexed.size!==n||swap.some((x,i)=>swap[x]!==i))throw Error("boards")
 function conj(i,g){
  return coords(qu[i].map(x=>mult[mult[g][x]][inv[g]]))
 }
 for(let [c,{i:x}] of q.Five.entries()){
  let deg=0,stabilizer=[]
  for(let g=0;g<720;g++){
    const t=conj(x,g)
    if(t===x)stabilizer.push(g)
    if(cls[t]===undefined){cls[t]=c;back[t]=inv[g];deg++}
    if(cls[t]!==c)throw Error("orbit")
  }
  if(deg*stabilizer.length!==720)throw Error("size")
  sizes[c]=deg;stabilizers.push(stabilizer)
 }
 let projected=[],passed=0
 const v=new Uint16Array(10),w=new Uint16Array(10)
 function project(x,y){
  v.fill(0);w.fill(0)
  const b=q.inds[x],c=q.inds[y]
  for(let i=0;i<10;i++)for(let j=0;j<10;j++)if(bad(b[i],c[j])){
   v[i]|=1<<j;w[j]|=1<<i
  }
  let upper=0
  for(let j=0;j<10;j++)upper+=L.max[w[j]]
  return upper>=lower&&L.optimistic(v,lower)
 }
 for(let [i,{i:x}]of q.Five.entries()){
   let t=[]
   for(let y=0;y<n;y++)if(project(x,y))t.push(y)
   passed+=t.length*sizes[i];projected.push(t)
 }
 function good(x){
   let g=inv[back[x]]
   return projected[cls[x]].map(z=>conj(z,g))
 }
 return {L,q,swap,cls,conj,stabilizers,sizes,projected,passed,good}
}
function enumerate(fixed,threshold=45){
const model=relations(fixed,threshold),{q,L,cls,swap:tt,good,passed,sizes}=model
let perm=fixed.perm,ind=Array.from({length:64},(_,i)=>i).filter(x=>x.toString(2).split("1").length==4),sub=ind.map(m=>[0,1,2,3,4,5].filter(i=>m&(1<<i))),pos=new Int8Array(64).fill(-1)
ind.forEach((s,i)=>pos[s]=i)
const P=fixed.P.map(p=>p.map(j=>1<<j))
function rel(t,r,out,b,flip=false){
 let p=P[t[r[0]]],q=P[t[r[1]]],f=P[t[r[2]]]
 for(let i=0;i<20;i++){
  let a=sub[i],bits=0
  for(let j=0;j<3;j++)for(let k=0;k<3;k++)if(j!==k){let e=pos[p[a[j]] | q[a[k]] | f[a[3-j-k]]]
  if(e>=0)bits|=(1<<(flip?19-e:e))}
  out[b+i]=bits
 }
}
let M=new Uint32Array(q.Qu.length*200),D=new Uint32Array(M.length)
for(let i=0;i<q.Qu.length;i++)for(let j=0;j<10;j++){rel(q.Qu[i],q.triples[j],M,200*i+20*j);rel(q.Qu[i],q.triples[j],D,200*i+20*j,true)}
function masks(x,y){
 let arr=new Uint32Array(2000)
 for(let i=0;i<10;i++)for(let j=0;j<10;j++){
  let base=i*200+20*j
  for(let u=0;u<20;u++){
   let m=M[200*x+20*i+u],z=D[200*y+20*j+19-u]
   while(m){let w=31-Math.clz32(m&-m);m=m&(m-1);arr[base+19-w]|=z}
  }
 }
 return arr
}
const possible=new Uint16Array(q.Qu.length*400);
for(let z=0;z<q.Qu.length;z++)for(let k=0;k<10;k++)for(let p=0;p<20;p++){
 for(let w=M[z*200+20*k+p];w;w&=w-1)possible[z*400+p*20+31-Math.clz32(w&-w)]|=1<<k;
}

const n=q.Qu.length,highest=tt.map((v,j)=>Math.max(cls[j],cls[v]))
const block=q.Qu.map(t=>{
 let a=0
 for(let i=10;i<20;i++){
   if(t.every(x=>perm[x][i]===i||perm[x][i]===19-i))a|=1<<(19-i)
 }
 return a
})
const maxHits=new Uint8Array(1024)
for(let m=1;m<1024;m++){
 let v=L.palette.filter((x,i)=>m>>i&1)
 maxHits[m]=v.some(g=>v.some(h=>!(g&h)))?2:1
}
const bit=x=>31-Math.clz32(x&-x),row=new Uint16Array(100)
const ny=new Uint8Array(10),sumy=new Uint8Array(10)
let searched=0,near=0,tri=0
const data=[],stats=[]
function exact(x,y,z,r){
 let k=0,sx=0
 ny.fill(0);sumy.fill(0)
 for(let i=0;i<10;i++){
  let supp=0,mass=0
  for(let j=0;j<10;j++,k++){
   let hit=0
   out:for(let l=0;l<20;l++)for(let a=r[k*20+l];a;a&=a-1){
    hit|=possible[400*z+l*20+bit(a)]
    if(hit===1023)break out
   }
   const v=1023-hit
   row[k]=v
   if(v){
    supp++;ny[j]++
    mass+=maxHits[v];sumy[j]+=maxHits[v]
   }
  }
  sx+=Math.min(10,supp+2,mass)
  if(sx+(9-i)*10<threshold)return
 }
 let sy=0
 for(let j=0;j<10;j++)sy+=Math.min(10,ny[j]+2,sumy[j])
 if(sy<threshold)return
 near++
 const b=new Uint16Array(100),c=new Uint16Array(100)
 for(let i=0;i<10;i++)for(let j=0;j<10;j++){
   for(let v=row[10*i+j];v;v&=v-1){
    b[10*i+bit(v)]|=1<<j;c[10*j+bit(v)]|=1<<i
   }
 }
 for(let mat of [b,c]){
  let h=0,u=0
  for(let i=0;i<10;i++){
    let active=0,sum=0
    for(let j=0;j<10;j++){
     let f=mat[u++];if(f){active++;sum+=maxHits[f]}
    }
    h+=Math.min(10,sum,active+2)
  }
  if(h<threshold)return
 }
 tri++
 data.push([x,y,z,Array.from(row)])
}
let tested=0,cut=0
const allowed=new Uint8Array(n)
for(let [i,t] of q.Five.entries()){
 let x=t.i
 if(highest[x]>i)continue
 let right=good(tt[x]).filter(y=>highest[y]<=i)
 let old=[tested,cut,tri]
 for(let y of good(x)){
  if(highest[y]>i)continue
  allowed.fill(0)
  for(let p of good(tt[y]))allowed[tt[p]]=1
  let F=null
  for(let z of right){
   if(!allowed[z])continue
   tested++
   if(block[x]&block[y]&block[z]){cut++;continue}
   if(!F)F=masks(x,y)
   searched++
   exact(x,y,z,F)
  }
 }
 stats.push([x,tested-old[0],cut-old[1],tri-old[2]])
}
return {threshold,orientations,passed,tested,cut,searched,near,tri,stats,data}
}
function verify(all){
 const {letters,p5,rank,latin}=oldFive(),W=all.threshold
 const matches=[], survivors=[]
 let checks=0,possible=0
 const tally=new Uint32Array(101)
 // For fixed positions of the first two alphabets, each of the ten
 // remaining old pairs has ten possible destinations. Discard only
 // if even independent choices of all ten images cannot work.
 const B=letters.map(box=>{
  const cells=new Uint8Array(120*100),symbol=new Uint8Array(100)
  for(let a=0;a<100;a++){
    const [x,y,z]=box[a];symbol[a]=10*z
    for(let j=0;j<120;j++)cells[j*100+a]=10*x+rank[j][y]
  }
  return {cells,symbol}
 })
 const hist=new Uint8Array(100),best=new Uint8Array(100)
 const letter=new Uint16Array(100),ais=new Uint8Array(100)
 const total=Array(101).fill(0)
 for(let [x,y,z,data] of all.data){
   let seen=0,potential=0,ar=[]
   for(let i=0;i<48;i++){
     const {cells,symbol}=B[i]
     for(let j=0;j<120;j++){
       const off=100*j
       let n=0
       for(let k=0;k<100;k++){
         const a=data[cells[off+k]]
         if(a){letter[n]=a;ais[n]=symbol[k];n++}
       }
       if(n<W)continue
       possible++
       hist.fill(0);best.fill(0)
       for(let k=0;k<n;k++){
         const h=ais[k]
         for(let a=letter[k];a;a&=a-1){
           let v=++hist[h+31-Math.clz32(a&-a)]
           if(v>best[h])best[h]=v
         }
       }
       let max=0
       for(let c=0;c<100;c+=10)max+=best[c]
       if(max<W)continue
       potential++
       for(let k=0;k<120;k++){
          let s=0
          for(let b=0;b<10;b++)s+=hist[10*b+rank[k][b]]
          if(s>=W)ar.push([i,j,k,s])
          seen=Math.max(seen,s)
          total[s]++;checks++
       }
     }
   }
   if(potential)survivors.push([x,y,z,potential,seen])
   if(ar.length)matches.push({x,y,z,ar})
 }
 const max=matches.reduce((m,z)=>Math.max(m,...z.ar.map(a=>a[3])),0)
 return {possible,checks,survivors,matches,max,total}
}
function normalized(A,images){
 const orders=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
 const alphabet='0123456789A',names=new Set(),records=[]
 for(let square of images){
   const H=square.map(s=>Array.from(s,y=>alphabet.indexOf(y)))
   const labels=[]
   for(let [a,b,c] of orders){
     let R=H.map(r=>r.slice())
     for(let i=0;i<11;i++)for(let j=0;j<11;j++){
       let r=[i,j,H[i][j]]
       R[r[a]][r[b]]=r[c]
     }
     let key="~",mapping=null,multiplicity=0
     const u=new Uint8Array(11),v=new Uint8Array(11)
     for(let q of A.P){
       for(let j=0;j<6;j++)u[5+j]=5+q[j]
       // After relabelling new points, normalize the old rows by
       // their images in the first new column. The same assignment
       // has to act on each old alphabet.
       let zero=q.indexOf(0)+5
       for(let i=0;i<5;i++)u[i]=u[R[i][zero]]-6
       for(let i=0;i<11;i++)v[u[i]]=i
       let word=""
       for(let i=0;i<11;i++)for(let j=0;j<11;j++)word+=alphabet[u[R[v[i]][v[j]]]]
       if(word<key){multiplicity=0;mapping=Array.from(u);key=word}
       if(word===key)multiplicity++
     }
     names.add(key);labels.push({key,multiplicity,mapping})
   }
   records.push(labels)
 }
 const unique=Array.from(names).sort()
 const groups=records.map(r=>r.map(z=>unique.indexOf(z.key)))
 const cls=groups.map(a=>Math.min(...a)),main=Array.from(new Set(cls)).sort((a,b)=>a-b)
 const representative=main.map(k=>images[cls.indexOf(k)])
 const subsets=main.map(k=>({k,frequency:cls.filter(u=>u===k).length,group:groups[cls.indexOf(k)],aut:records[cls.indexOf(k)][0].multiplicity}))
 return {unique,main,representative,subsets,groups}
}
function images(A,ans){
 const {latin,p5}=oldFive(),{Qu}=quints(A)
 const result=[]
 for(let {x,y,z,ar} of ans.matches){
   const X=Qu[x].map(j=>A.P[j]),Y=Qu[y].map(j=>A.P[j]),Z=Qu[z].map(j=>A.P[j])
   for(let [i,j,k,count]of ar){
     const R=Array.from({length:11},(_,r)=>Array.from({length:11},(_,c)=>r===c?r:-1))
     for(let a=0;a<5;a++){
       for(let b=0;b<5;b++)R[a][Number(latin[i][5*a+b])]=b
       for(let t=0;t<6;t++){
         R[a][t+5]=X[a][t]+5
         R[Y[p5[j][a]][t]+5][t+5]=a
         R[Z[p5[k][a]][t]+5][a]=t+5
       }
     }
     for(let a=0;a<11;a++)if(R[a][a]!==a||R[a].includes(-1)||new Set(R[a]).size!==11||new Set(R.map(r=>r[a])).size!==11)throw Error("latin")
     result.push(R.map(r=>r.map(v=>"0123456789A"[v]).join('')))
   }
 }
 return result
}
const all=enumerate(A,45),checked=verify(all),extra=normalized(A,images(A,checked))
const ref=JSON.parse(require('node:fs').readFileSync(__dirname+'/markings-01.json','utf8'))
const earlier=normalized(A,ref.arrays.map(t=>t.rows))
if(JSON.stringify(earlier.unique)!==JSON.stringify(extra.unique))throw Error("extremizers differ")
console.log(JSON.stringify({all,checked,extra,earlier}))
