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
 chk(Math.max(...per)<15)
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
function win(d,L,F){
 const line=Array.from({length:100},()=>new Uint8Array(10))
 for(let [x,y,z]of F)line[10*x+y][z]=1
 const profiles={},leaders=[],seen=Array(51).fill(0)
 for(let p=0;p<48;p++)for(let j=0;j<120;j++){
   let hist=Array.from({length:10},()=>new Uint8Array(10))
   for(let [x,y,z]of L.points[p]){
    let r=line[10*x+L.rel[j][y]]
    for(let t=0;t<10;t++)hist[z][t]+=r[t]
   }
   for(let k=0;k<120;k++){
     let h=L.rel[k].map((t,z)=>hist[z][t]),s=h.reduce((a,b)=>a+b)
     if(s>50)throw Error("large")
     seen[s]++
     if(s>=45)leaders.push([p,j,k])
   }
 }
 return {seen,leaders}
}
function canon(d,S){
 const M=S.map(r=>Array.from(r,x=>parseInt(x,11)))
 const V=M.map((_,i)=>i),N=d.all(V.slice(5)),s="0123456789A"
 return d.all([0,1,2]).map(([a,b,c])=>{
  const T=M.map(r=>r.slice())
  for(let i of V)for(let j of V){
    let z=[i,j,M[i][j]];T[z[a]][z[b]]=z[c]
  }
  const encode=(p,Y)=>{
    let g=new Array(p.length*p.length)
    for(let r=0;r<p.length;r++)for(let k=0;k<p.length;k++)if(!Y||r>=5||k>=5)
      g[p[r]*p.length+p[k]]=s[p[T[r][k]]]
    return g.join('')
  }
  let smallest="~",old=[]
  for(let p of d.perm){
    const h=encode(p,false)
    if(h<smallest){old.length=0;smallest=h}
    if(h===smallest)old.push(p)
  }
  let best="~",count=0,witness
  for(let q of N)for(let p of old){
   const g=p.concat(q),x=encode(g,true)
   if(x<best){best=x;count=0;witness=g}
   if(x===best)count++
  }
  return {order:[a,b,c],key:smallest+best,count,witness}
 })
}
function remark(d,S,raw){
 if(raw.sub.length!==1)throw Error("more Q")
 const M=S.map(r=>Array.from(r,x=>parseInt(x,11))),r=[]
 for(let p of d.perm){
   let q=d.I.map(i=>M[i][p[i]])
   if(new Set(q).size!==5)continue
   const cols=p.concat([5,6,7,8,9,10])
   const rows=M.map(line=>cols.map(j=>line[j]<5?q.indexOf(line[j]).toString():line[j].toString(11).toUpperCase()).join(''))
   const diag=p===d.perm[0]
   const v=diag?raw:recount(rows)
   if(diag!==(v.extend===55)||v.extend<55)throw Error("other marking")
   r.push([p.join(''),q.join(''),v.extend,v.total])
 }
 return r
}
function census(done){
 const d=geometry(),L=letters(d),arrays=[],boardScores=[]
 const ids=done.result.filter(z=>z[1]===done.hi).flatMap(([x])=>[x,...done.groups.find(r=>r[0]===x)[1].map(q=>q[0])])
 for(let i of ids){
  let B=done.G[i].slice(0,3),F=d.chart(...B),scores=win(d,L,F)
  boardScores.push({i,B,size:F.length,...scores})
  for(let arg of scores.leaders){
    let rows=restore(d,L,B,arg),v=recount(rows),labels=canon(d,rows)
    let alternatives=remark(d,rows,v)
    arrays.push({i,arg,rows,per:v.per,tot:v.total,profile:v.profile,alternatives,labels})
  }
 }
 const keys=Array.from(new Set(arrays.flatMap(z=>z.labels.map(p=>p.key)))).sort()
 let summary=arrays.map(({i,arg,tot,alternatives,labels})=>{
  let iso=labels.map(v=>keys.indexOf(v.key))
  return {i,arg,tot,iso,main:Math.min(...iso),stabilizers:labels.map(v=>v.count),other:alternatives.slice(1)}
 })
 const M=new Set(summary.map(t=>t.main))
 return {boardScores,oriented:keys.length,main:M.size,summary,keys,arrays}
}
const fs=require('node:fs');
const done=JSON.parse(fs.readFileSync(__dirname+'/finish-02.json','utf8'));
console.log(JSON.stringify(census(done)))
