"use strict";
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
console.log(JSON.stringify(recount(["023416587A9","41023789A56","3421087A965","104329A5678","23104A96587","6978A503421","5A879064312","95A68217034","A6957120843","785A6342190","8769543120A"])))
