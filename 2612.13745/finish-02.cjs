"use strict";
// Reconstruct an actual failure set for a labelled board triple independently.
// Old letters are the five permutation slots. A pair is specified by the
// slots it uses, in decreasing binary mask order.
function geometry(){
const seq=n=>Array.from({length:n},(_,i)=>i)
const all=a=>a.length?a.flatMap(i=>all(a.filter(k=>k!==i)).map(p=>[i,...p])):[[]]
const I=seq(5),J=seq(6),perm=all(I),d=all(J).filter(p=>p.every((x,i)=>i!==x))
const choices=I.map(k=>d.filter(p=>p[0]===k+1))
const boards=[]
function add(B){
 if(B.length===5){boards.push(B);return}
 for(let p of choices[B.length])if(B.every(w=>w.every((x,i)=>x!==p[i])))add(B.concat([p]))
}
add([])
if(boards.length!==9408)throw Error("cover")
const masks=n=>seq(1<<n).filter(b=>b.toString(2).split("1").length===3)
const rank=masks(5).reverse(),old=rank.map(b=>I.filter(i=>!(b>>i&1)))
const trip=seq(64).filter(b=>b.toString(2).split("1").length===4)
const labels=new Map(trip.map((m,i)=>[m,i]))
const mem=new Map()
function table(a){
 if(mem.has(a))return mem.get(a)
 const B=boards[a]
 const R=old.map(([i,j,k])=>{
  let M=new Uint32Array(20)
  for(let x=0;x<6;x++)for(let y=0;y<6;y++)if(y!==x)for(let z=0;z<6;z++)if(z!==x&&z!==y){
   const L=labels.get((1<<B[i][x])|(1<<B[j][y])|(1<<B[k][z]))
   if(L!==undefined)M[labels.get((1<<x)|(1<<y)|(1<<z))]|=1<<L
  }
  return M
 })
 mem.set(a,R)
 return R
}
const bit=x=>31-Math.clz32(x&-x)
function chart(x,y,z){
 const U=table(x),V=table(y),W=table(z),grid=[]
 for(let i=0;i<10;i++)for(let j=0;j<10;j++){
  let req=new Uint32Array(20)
  for(let p=0;p<20;p++)for(let m=U[i][p];m;m&=m-1)req[19-bit(m)]|=V[j][19-p]
  for(let k=0;k<10;k++){
   let ok=false
   outer:for(let r=0;r<20;r++)for(let t=W[k][r];t;t&=t-1)
     if(req[r]>>(19-bit(t))&1){ok=true;break outer}
   if(!ok)grid.push([i,j,k])
  }
 }
 return grid
}
return {chart,boards,I,perm,rank,all}
}
function letters(d){
 let {I,perm,rank}=d
 let R=I.map(i=>perm.filter(p=>p.every((v,j)=>(i===j)===(v===j))))
 let pair=(a,b)=>rank.indexOf((1<<a)|(1<<b))
 let words=[],points=[]
 function next(B){
  if(B.length<5){
   for(let r of R[B.length])if(B.every(t=>t.every((z,i)=>z!==r[i])))next(B.concat([r]))
   return
  }
  const p=[]
  for(let x=0;x<5;x++)for(let y=0;y<5;y++)if(x!==y)
  for(let z=x+1;z<5;z++)for(let t=0;t<5;t++)if(t!==z&&t!==y&&B[z][t]!==B[x][y]){
    p.push([pair(x,z),pair(y,t),pair(B[x][y],B[z][t])])
  }
  if(p.length!==100)throw Error("old count")
  words.push(B.map(r=>r.join('')))
  points.push(p)
 }
 next([])
 const rel=perm.map(p=>rank.map(m=>{
   let [x,y]=I.filter(i=>m>>i&1)
   return pair(p[x],p[y])
 }))
 return {points,words,rel}
}
function meet(d,L,F,target=37){
 const {points,words,rel}=L
 let score=target-1,ever=[],groups=0,perms=0
 const hits=new Uint16Array(100)
 for(let [x,y,z] of F)hits[10*x+y]|=1<<z
 const left=new Uint16Array(100),indexes=new Uint16Array(100),a=new Uint16Array(100)
 for(let b=0;b<48;b++){
   let q=points[b]
   for(let j=0;j<120;j++){
    let w=rel[j],M=0
    for(let i=0;i<100;i++){
     let [x,y,z]=q[i],F=hits[10*x+w[y]]
     if(F){a[M]=F;indexes[M++]=z}
    }
    if(M<target||M<score)continue
    groups++
    for(let k=0;k<120;k++){
     let r=rel[k],v=0
     perms++
     for(let i=0;i<M;i++)v+=a[i]>>r[indexes[i]]&1
     if(v>=score&&v>=target){
      if(v>score)ever.length=0
      score=v;ever.push([b,j,k])
     }
    }
   }
 }
 return {score:ever.length?score:0,n:ever.length,first:ever[0],groups,perms}
}
// Merge only by witnessed permutations, never by degree sequences alone.
function reduce(d,L,arrays) {
 const axes=d.all([0,1,2]),I=[0,1,2]
 const profile=F=>I.map(j=>{
   let a=Array(10).fill(0)
   for(let p of F)a[p[j]]++
   return a
 })
 const key=p=>p.map(a=>a.slice().sort((a,b)=>a-b).join('.')).sort().join('/')
 const iso=(r,F,q,H)=>{
  let present=new Uint8Array(1000)
  for(let [x,y,z]of H)present[(x*10+y)*10+z]=1
  for(let [a,b,c] of axes){
   let sets=[a,b,c].map((p,i)=>L.rel.filter(u=>u.every((v,j)=>q[i][v]===r[p][j])))
   if(sets.some(v=>!v.length))continue
   for(let f of sets[0])for(let g of sets[1]){
    inner:for(let h of sets[2]){
      for(let p of F)if(!present[(10*f[p[a]]+g[p[b]])*10+h[p[c]]])continue inner
      return [[a,b,c],d.perm[L.rel.indexOf(f)],d.perm[L.rel.indexOf(g)],d.perm[L.rel.indexOf(h)]]
    }
   }
  }
  return false
 }
 let groups=[],ps=arrays.map(profile),ks=ps.map(key)
 loop:for(let i=0;i<arrays.length;i++){
  for(let v of groups){
   const j=v[0]
   if(ks[i]!==ks[j])continue
   let w=iso(ps[i],arrays[i],ps[j],arrays[j])
   if(w){v[1].push([i,w]);continue loop}
  }
  groups.push([i,[]])
 }
 return groups
}
function restore(d,L,args,params){
 let [b,f,g]=params,[x,y,z]=args.map(j=>d.boards[j])
 const T=Array.from({length:11},(_,i)=>Array.from({length:11},(_,j)=>i===j?i:-1))
 for(let i=0;i<5;i++){
  for(let j=0;j<5;j++)T[i][Number(L.words[b][i][j])]=j
  for(let t=0;t<6;t++){
   T[i][5+t]=5+x[i][t]
   T[5+y[d.perm[f][i]][t]][5+t]=i
   T[5+z[d.perm[g][i]][t]][i]=5+t
  }
 }
 for(let i=0;i<11;i++){
  if(T[i][i]!==i||T[i].some(x=>x<0)||new Set(T[i]).size!==11||new Set(T.map(r=>r[i])).size!==11)throw Error("Latin")
 }
 return T.map(row=>row.map(z=>z.toString(11).toUpperCase()).join(''))
}
function finish(pass){
 const d=geometry(),L=letters(d),G=pass.rows.filter(v=>v[5]),H=G.map(v=>d.chart(...v)),groups=reduce(d,L,H)
 if(G.length!==pass.left)throw Error("incomplete")
 const result=groups.map(([i])=>{
   let v=meet(d,L,H[i],37)
   return [i,v.score,v.n,v.groups,v.perms,v.first||null]
 })
 const hi=Math.max(...result.map(z=>z[1]))
 const winners=result.filter(z=>z[1]===hi).map(t=>restore(d,L,G[t[0]],t[5]))
 return {threshold:37,G,groups,result,hi,winners}
}
const fs=require('node:fs');
const pass=JSON.parse(fs.readFileSync(__dirname+'/filter-02.json','utf8'));
console.log(JSON.stringify(finish(pass)))
