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
   let sets=[a,b,c].map((p,i)=>L.rel.filter(u=>u[9]===9&&u.every((v,j)=>q[i][v]===r[p][j])))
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

function cuts(d,L){
 const T=d.all([0,1,2,3,4,5]).filter(p=>p.every((v,i)=>((i<3)===(v<3))===(p[0]<3)))
 const has=t=>t.every((v,i)=>((i<3)===(v<3))===(t[0]<3))
 const ids=d.boards.map((B,i)=>B.every(has)?i:-1).filter(v=>v>=0)
 if(T.length!==72||ids.length!==48||d.rank[9]!==3)throw Error('order')
 const tag=B=>B.map(t=>t.join('')).sort().join('-')
 const by=new Map(ids.map(x=>[tag(d.boards[x]),x]))
 const map=T.map(p=>ids.map(x=>by.get(tag(d.boards[x].map(t=>p.map((_,j)=>p[t[p.indexOf(j)]]))))))
 if(map.some(q=>q.some(v=>v==null)||new Set(q).size!==48))throw Error("conjugation")
 const roots=[],ex=[],include={},represented={}
 let coverage=0,classes=[]
 function visit(B,stab){
  if(B.length===3){
   let F=d.chart(...B)
   const mixed=v=>[1,2].includes(d.rank[v]&3)
   const y=F.filter(r=>r.filter(mixed).length%2===0)
   if(F.length-y.length!==504)throw Error("parity")
   const size=T.length/stab.length
   const [x,a,b]=B
   const g=d.boards[x]
   const cyclic=x===a&&a===b&&g.some(t=>{
    let w=t.slice(),n=0
    for(let i=0;i<5;i++){
     if(w.some((v,j)=>v===j)||!g.some(p=>p.join()===w.join()))return false
     w=w.map(j=>t[j]);n++
    }
    return n===5&&w.every((v,j)=>v===j)
   })
   if(cyclic!==(y.length===18))throw Error("case")
   coverage+=size;include[y.length]=(include[y.length]||0)+size
   represented[y.length]=(represented[y.length]||0)+1
   const s=JSON.stringify(y)
   if(!Object.hasOwn(classes,s)){classes[s]=roots.length;roots.push([B,0]);ex.push(y)}
   roots[classes[s]][1]+=size
  }else for(let j=0;j<48;j++){
    let x=ids[j]
    if(stab.every(r=>r[j]>=x))visit(B.concat(x),stab.filter(r=>r[j]===x))
  }
 }
 visit([],map)
 if(coverage!==48**3)throw Error("total")
 const leaders=reduce(d,L,ex)
 let groups=leaders.map(([k,G])=>{
  let freq=roots[k][1]
  for(let [p]of G)freq+=roots[p][1]
  return {k,B:roots[k][0],size:ex[k].length,freq,exceptions:ex[k]}
 })
 return {coverage,include,represented,types:roots.length,groups}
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
function recount(rows){
 const M=rows.map(u=>[...u].map(x=>parseInt(x,11))),V=M.map((_,i)=>i)
 const I=V.slice(0,5),J=V.slice(5)
 const chk=w=>{if(!w)throw Error("example")}
 chk(V.length===11)
 for(let i of V){
  chk(M[i].length===11&&M[i][i]===i&&M[i].every(x=>V.includes(x)))
  chk(new Set(M[i]).size===11&&new Set(V.map(j=>M[j][i])).size===11)
  if(i<5)chk(I.every(j=>M[i][j]<5))
 }
 const permutations=I.map(i=>J.map(j=>M[i][j])).concat(I.map(i=>J.map(j=>J.find(r=>M[r][j]===i))),I.map(i=>J.map(j=>J.find(r=>M[r][i]===j))))
 const comb=(v,k)=>k===0?[[]]:v.length<k?[]:comb(v.slice(1),k-1).map(r=>[v[0],...r]).concat(comb(v.slice(1),k))
 const cuts=comb(J.slice(1),2).map(r=>r.concat(5))
 const test=(p,S)=>new Set(J.map(j=>S.includes(j)===S.includes(p[j-5]))).size===1
 const per=cuts.map(S=>permutations.filter(p=>test(p,S)).length)

 let sub=[]
 for(let C of comb(V,5)){
   let g={}
   for(let r of V){
    let key=C.reduce((h,c)=>h|1<<M[r][c],0)
    ;(g[key]??=[]).push(r)
   }
   for(let t of Object.values(g))if(t.length===5)sub.push([C,t])
 }
 const count=new Map()
 for(let i=0;i<5;i++)for(let j=0;j<5;j++)if(i!==j)
 for(let a=i+1;a<5;a++)for(let b=0;b<5;b++)if(b!==a&&b!==j&&M[i][j]!==M[a][b])
   count.set([i,j,a,b].join(''),0)
 chk(count.size===100)
 let total=0
 function row(r,c,s,k){
   if(r===11){chk(count.has(k));count.set(k,count.get(k)+1);total++;return}
   for(let j of V)if(j!==r&&!(c>>j&1)&&!(s>>M[r][j]&1))
    row(r+1,c|1<<j,s|1<<M[r][j],r<5&&j<5?k+r+j:k)
 }
 row(0,0,0,"")
 let profile={}
 for(let y of count.values())profile[y]=(profile[y]||0)+1
 return {rows,per,sub,profile,total,extend:100-(profile[0]||0),counts:[...count]}
}
function witness(d,L,examples){
 return examples.map((a,i)=>Object.entries(a).map(([e,g])=>{
   let rows=restore(d,L,g.slice(0,3),g.slice(3)),v=recount(rows)
   if((Math.max(...v.per)===15)!==(i!==2)||v.extend!==Number(e))throw Error("case")
   return [v.extend,g,rows,v.total,v.sub.length,v.profile]
 }))
}
function oldTable(d,L){
 const Q=[],matrix={},markings={}
 function next(i,rows){
  if(i===5){
    const trans=d.perm.filter(p=>new Set(p.map((v,j)=>rows[j][v])).size===5)
    let inter=0
    for(let a of d.rank)for(let b of d.rank){
      const sy=new Set()
      for(let x of d.I)if(a>>x&1)for(let y of d.I)if(b>>y&1)sy.add(rows[x][y])
      inter+=Number(sy.size===2)
    }
    const h=trans.length+"-"+inter
    markings[h]=(markings[h]||0)+1
    Q.push(rows.map(r=>r.join('')))
    return
  }
  for(let p of d.perm)if(p[0]===i&&rows.every(r=>r.every((t,j)=>t!==p[j])))next(i+1,rows.concat([p]))
 }
 next(1,[d.I])
 for(let [id,pts]of L.points.entries())for(let r of d.rank)for(let s of d.rank)for(let t of d.rank){
   let a=0,M=0
   for(let i of d.I)for(let j of d.I)a+=(r>>i&1)&(s>>j&1)&(t>>Number(L.words[id][i][j])&1)
   const mix=v=>Number(v!==0&&(v&(v-1))===0)
   for(let [x,y,z]of pts)M+=Number((mix(r&d.rank[x])^mix(s&d.rank[y])^mix(t&d.rank[z]))===0)
   matrix[a]??={}
   matrix[a][M]=(matrix[a][M]||0)+1
 }
 return {reduced:Q.length,markings,matrix}
}
function countAll(d,L,triple,record){
 const F=d.chart(...triple),M=new Uint16Array(100)
 for(let [i,j,k]of F)M[i*10+j]|=1<<k
 let totals=Array(101).fill(0)
 for(let b=0;b<48;b++)for(let p=0;p<120;p++){
  let a=L.points[b],f=L.rel[p],volume=new Uint8Array(100)
  for(let [i,j,k]of a)for(let s=M[10*i+f[j]];s;s&=s-1)volume[10*k+31-Math.clz32(s&-s)]++
  for(let r=0;r<120;r++){
    let v=L.rel[r],n=0
    for(let t=0;t<10;t++)n+=volume[10*t+v[t]]
    let z=100-n
    totals[z]++
    if(record[z]===undefined)record[z]=[...triple,b,p,r]
  }
 }
 return totals
}
function spectrum(d,L,C){
 const counts=[Array(101).fill(0),Array(101).fill(0)]
 const examples=[{},{},{}]
 for(let g of C.groups){
  let i=g.size===18?0:1,v=countAll(d,L,g.B,examples[i])
  for(let e=0;e<=100;e++)counts[i][e]+=v[e]*g.freq*10*120
 }
 if(counts.flat().reduce((s,x)=>s+x,0)!==10*48**3*48*120**3)throw Error("coverage")
 const info=[]
 for(let b of [[0,0,828],[0,0,1034],[0,0,9],[1,2,3],[0,4,13],[4,5,6]]){
  let t=countAll(d,L,b,examples[2])
  info.push([b,t])
  if(Object.keys(examples[2]).length===46)break
 }
 return {counts,examples,info}
}
const d=geometry(),L=letters(d),cut=cuts(d,L),old=oldTable(d,L)
const distribution=spectrum(d,L,cut),checks=witness(d,L,distribution.examples)
for(let [i,records]of checks.entries())for(let [e,args,rows,total,sub]of records){
 if(sub!==((i!==2&&e>68)?3:1))throw Error("subsquare count")
}
console.log(JSON.stringify({cut,old,distribution,checks}))
