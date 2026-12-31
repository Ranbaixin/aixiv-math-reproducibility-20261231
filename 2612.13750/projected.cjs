'use strict'
// Fourth bound. Divide by x^3, or take its polynomial part, before translating x=1+z.
// Standard JavaScript. Integer coefficients are always checked for exactness.
function test(ok, what) { if (!ok) throw Error(JSON.stringify(what)) }
const idx = n => Array.from({length:n},(_,i)=>i)
const trim = p => {
  while(p.length>1 && p.at(-1)===0) p.pop()
  test(p.every(Number.isSafeInteger),p)
  return p
}
function plus(...polys){
  const a = Array(Math.max(...polys.map(p=>p.length))).fill(0)
  for(const p of polys) for(let j=0;j<p.length;j++) a[j]+=p[j]
  return trim(a)
}
const mul = (p,q) => {
  const a = Array(p.length+q.length-1).fill(0)
  for(let i=0;i<p.length;i++) for(let j=0;j<q.length;j++) a[i+j]+=p[i]*q[j]
  return trim(a)
}
const neg = p=>p.map(t=>-t), sub = (p,q)=>plus(p,neg(q))
const same = (p,q)=>p.length===q.length&&p.every((v,i)=>v===q[i])
const below = (p,q)=>sub(q,p).every(t=>t>=0)
const shift = p=>[0,...p]
const one = p=>p.reduce((a,b)=>a+b,0)
const yy = [[1]]
for(let i=1;i<=38;i++) yy.push(mul(yy[i-1],[1,1]))
const y = i=>{test(!!yy[i],['index',i]);return yy[i]}
const extra=plus(y(3),neg(y(2)),[-2,-2])
const pair=(a,b)=>a<=b?[a,b]:[b,a]
const count=(n,edges)=>{
  const d=Array(n).fill(0)
  for(const [a,b] of edges){d[a]++;d[b]++}
  return d
}
function complete(n,edges){
  const all=edges.slice()
  count(n,edges).forEach((d,i)=>{test(d<=3,[n,edges]);for(let j=d;j<3;j++)all.push([i,n])})
  return all
}
function live(n,edges){
  const adj=idx(n+1).map(()=>[])
  complete(n,edges).forEach(([a,b],i)=>{adj[a].push([b,i]);adj[b].push([a,i])})
  let time=0,bad=false,seen=Array(n+1).fill(0)
  function walk(v,parent){
    let lo=seen[v]=++time
    for(const [u,k] of adj[v]) if(k!==parent){
      if(seen[u])lo=Math.min(lo,seen[u])
      else {
        const w=walk(u,k)
        if(w>seen[v])bad=true
        lo=Math.min(lo,w)
      }
    }
    return lo
  }
  walk(n,-1)
  return !bad && time===n+1
}
// Inclusion-exclusion for all edge subsets of the completed graph.
// The subset sum also detects bridges without using the recursion.
function direct(n,edges){
  const all=complete(n,edges), m=all.length, beta=m-n
  const parent=idx(n+1), coeff=Array(m+1).fill(0)
  const find=v=>{while(parent[v]!==v)v=parent[v];return v}
  let connected=false
  function branch(i,b,sign){
    if(i===m){coeff[b]+=sign;if(b===m-n&&sign===1&&parent.filter((v,j)=>v===j).length===1)connected=true;return}
    branch(i+1,b,-sign)
    let a=find(all[i][0]),c=find(all[i][1])
    if(a===c)branch(i+1,b+1,sign)
    else {parent[a]=c;branch(i+1,b,sign);parent[a]=a}
  }
  branch(0,0,1)
  if(!connected)return [0]
  let q=[0],power=[1]
  for(let i=0;i<=m;i++){
    if(coeff[i])q=plus(q,power.map(u=>u*coeff[i]*(beta%2?-1:1)))
    power=mul(power,[1,-1])
  }
  if(q.length===1&&q[0]===0)return [0]
  const k=edges.length-n
  if(k>=0)return Array(k).fill(0).concat(q)
  test(q.slice(0,-k).every(x=>!x),['negative power',q,n,edges])
  return q.slice(-k)
}
const memo=new Map()
function W(n,edges){
  if(n===0)return [1]
  const id=n+':'+edges.map(([a,b])=>Math.min(a,b)*n+Math.max(a,b)).sort((a,b)=>a-b).join('.')
  if(memo.has(id))return memo.get(id)
  let p=[0]
  if(live(n,edges)){
    const d=count(n,edges), v=d.indexOf(Math.min(...d))
    test(v>=0&&d[v]<3,id)
    const subedges=[],kids=[],down=i=>i>v?i-1:i
    for(const [a,b] of edges){
      if(a===v||b===v)kids.push(down(a===v?b:a))
      else subedges.push([down(a),down(b)])
    }
    const left=W(n-1,subedges)
    p=kids.length<=1?mul(y(1),left):plus(shift(left),W(n-1,subedges.concat([kids])))
  }
  memo.set(id,p)
  return p
}
const tetra=[[0,1],[0,2],[0,3],[2,3],[1,3],[1,2]]
const multi=[[0,1],[0,1],[2,3],[2,3],[0,2],[1,3]]
const theta=[[0,1],[0,1],[0,1]]
function expand(vertices,core,lengths){
  let n=vertices,e=[]
  core.forEach(([a,b],i)=>{
    while(--lengths[i]>0){e.push([a,n]);a=n++}
    e.push(pair(a,b))
  })
  return [n,e]
}
function paths(n,k,fn,prefix=[]){
  if(k===1){fn([...prefix,n]);return}
  for(let i=1;i<=n-k+1;i++)paths(n-i,k-1,fn,[...prefix,i])
}

// Every basic cycle set in a subcubic graph is a vertex-disjoint union.
function cycles(vertices,edges){
  const out=[]
  for(let mask=1;mask<2**edges.length;mask++){
    const picked=idx(edges.length).filter(i=>mask&(1<<i)), part=vertices?idx(vertices):[]
    const d=Array(vertices).fill(0)
    let k=0,h=a=>{while(a!==part[a])a=part[a];return a}
    for(const i of picked){
      const [a,b]=edges[i]
      d[a]++; d[b]++
      if(h(a)===h(b))k++
      else part[h(a)]=h(b)
    }
    if(!d.some(t=>t!==0&&t!==2)) out.push({k,picked,c:(-2)**k})
  }
  return out
}
function structures(){
 const K=idx(9).map(i=>[Math.floor(i/3),3+i%3])
 const P=[[0,1],[0,2],[1,2],[3,4],[3,5],[4,5],[0,3],[1,4],[2,5]]
 const inflate=(edges,i)=>{
   const [a,b]=edges[i]
   return edges.filter((e,j)=>j!==i).concat([[a,4],[4,5],[4,5],[5,b]])
 }
 return {K,P,A:inflate(tetra,0),B:inflate(multi,4),D:inflate(multi,0)}
}
function sparse(core){
 const terms=idx(1<<9).map(i=>i===0?[0]:W(6,core.filter((_,j)=>!(i&(1<<j)))))
 terms[0]=neg(shift(terms[1]))
 for(let j=0;j<9;j++)
   for(let i=0;i<512;i++)if(!(i&(1<<j)))terms[i]=sub(terms[i],terms[i^(1<<j)])
 const entries=terms.map((poly,i)=>[poly,idx(9).filter(j=>i&(1<<j))]).filter(([P])=>!same(P,[0]))
 return {entries,terms,call:(t)=>{
   let res=[0]
   for(const [p,bits] of entries){
     let v=0;for(const k of bits)v+=t[k]-1
     res=plus(res,mul(p,y(v)))
   }
   return res
 }}
}

const modes=Object.entries(structures())
const eps=["000000000","000000001","000001010","001010100","001010101","001110110","011101110","011101111","011111111"]
let Ks=modes.map(([k,c])=>sparse(c))

const scale=(p,d)=>p.map(v=>v*d)
function block(b,k){let r=k%b,t=(k-r)/b;return plus(scale(y(t),b-r),scale(y(t+1),r))}
const flip=p=>p.reduceRight((a,b)=>plus([b],mul(a,y(1))),[0])

// All polynomial arrays natively use x, low powers first. flip() substitutes x=1+z.
const trunc=(p,r=3)=>p.length>r?trim(p.slice(r)):[0]
const checked=p=>flip(trunc(p))
const sum=a=>a.reduce((s,v)=>s+v,0)
const NN=a=>a.every(v=>v>=0)
const out={divideBeforeShift:true,cores:[],table:[],bases:[],tight:[],separation:[],enumerated:0,shorter:0,full:0,unshiftedFailures:0}
const tag=(a)=>a.join('')
const Y=y(1),Z=[-1,1],Y1=plus(Y,[1]),Y2=plus(Y,[2]),R=mul(Z,Y1)
const C0=[20,-18,-36,25,22,-6,-6,-1]
const C7=mul(mul(Z,Z),mul(Y1,Y2))
const perms=[[0,4,8],[0,5,7],[1,3,8],[1,5,6],[2,3,7],[2,4,6]]
const rc=i=>[Math.floor(i/3),i%3]
const stars=idx(6).map(i=>idx(9).filter(v=>i<3?rc(v)[0]===i:rc(v)[1]===i-3))
const eq=(e,f)=>rc(e)[0]===rc(f)[0]||rc(e)[1]===rc(f)[1]
const crosses=idx(9).map(e=>idx(9).filter(f=>eq(e,f)))
const pairs=idx(9).flatMap(e=>idx(e).filter(f=>!eq(e,f)).map(f=>[f,e]))
const add=(t,g)=>sum(g.map(i=>t[i]))
const values=(t,B)=>B.map(A=>add(t,A))
function formula(t){
 const list=(groups,d)=>plus(...values(t,groups).map(a=>y(a-d)))
 const X=list(crosses,2), P=list(perms,2), L=list(stars,1), Q=list(pairs,1)
 const S=plus(...t.map(y))
 return sub(plus(y(sum(t)-3),C0),plus(X,P,mul(R,plus(L,Q)),mul(C7,S)))
}
const best=N=>[...eps[N%9]].map(v=>Number(v)+Math.floor(N/9))
const cost=N=>sub(y(N-3),formula(best(N)))
// Confirm the decomposition in the manuscript using every edge subset.
for(let h=0;h<modes.length;h++){
 const [key,core]=modes[h], {entries,terms}=Ks[h], masks=new Set()
 for(let i=1;i<512;i++){
  const es=core.filter((_,j)=>!(i&(1<<j)))
  test(same(W(6,es),direct(6,es)),['independent graph',key,i])
 }
 for(const {picked,k} of cycles(6,core)){
   const bit=511-sum(picked.map(i=>2**i))
   test(bit>0&&same(terms[bit],scale(y(6+k-picked.length),(-1)**k)),['pack',key,k,picked])
   masks.add(bit)
 }
 test(same(terms[511],y(6)),['empty',key]);masks.add(511)
 let extraPositive=[],other=0
 const positive=mul(R,y(2)), used=new Set()
 for(let [p,bits]of entries){
   const bit=sum(bits.map(i=>2**i))
   if(masks.has(bit))continue
   if(NN(flip(neg(p)))){
     if(!bits.length) test(NN(checked(neg(p)).slice(1)),['core shift',key])
     else {
       const residual=[Y,y(2),y(3)].map(v=>mul(R,v))
       residual.push(mul(C7,Y),mul(mul(R,R),Y))
       test(residual.some(v=>same(neg(p),v)),['pattern',key,p])
     }
     other++;continue
   }
   test(same(p,positive),['exception',key,p,bits])
   const j=entries.findIndex(([q,c],j)=>!used.has(j)&&c.length===4&&bits.every(b=>c.includes(b))&&same(q,neg(mul(R,y(3)))))
   test(j!==-1,['no payment',key,bits])
   used.add(j)
   extraPositive.push([tag(bits),tag(entries[j][1])])
 }
 if(h===0){
   const predicted=new Map()
   const set=(bits,p)=>predicted.set(sum(bits.map(i=>2**i)),p)
   set([],C0);set(idx(9),y(6))
   for(const B of crosses)set(B,neg(y(3)))
   for(const B of perms)set(B,neg(y(1)))
   for(const B of stars)set(B,neg(mul(R,y(2))))
   for(const B of pairs)set(B,neg(mul(R,y(1))))
   for(let i=0;i<9;i++)set([i],neg(mul(C7,y(1))))
   test(terms.every((p,i)=>same(p,predicted.get(i)||[0])),'bipartite symbolic')
 }
 for(let j=0;j<9;j++){
    const t=idx(9).map(k=>1+Number(k===j))
    test(same(Ks[h].call(t),[0]),[key,'one root edge',j])
 }
 out.cores.push({key,nonzero:entries.length,cycleTerms:masks.size-1,other,extraPositive})
}
// The remainders for balanced placements.
const pR=[[0],[0],[1],[3,1],[2,1],[2,2],[3,2],[1,1],[0]]
const bR=[0,0,1,3,4,4,3,1,0]
for(let r=0;r<9;r++){
  const u=[...eps[r]].map(Number)
  const q=Math.floor(5*r/9),X=values(u,crosses),P=values(u,perms),L=values(u,stars),Q=values(u,pairs)
  function diff(list){return sub(plus(...list.map(y)),block(list.length,sum(list)))}
  test(same(diff(L),[0])&&same(diff(P),trim([0,0,...pR[r]]))&&
      same(diff(Q),trim([0,0,bR[r]])),'power table')
  const defect=a=>sum(a.map(v=>(v-q)*(v-q-1)/2))
  const c=defect(X)
  test(c===[0,0,1,0,1,1,0,1,0][r],'square norm')
  const alts=new Set()
  for(let mask=0;mask<512;mask++){
    const v=idx(9).map(i=>Number(!!(mask&(1<<i))))
    if(sum(v)!==r)continue
    const A=values(v,crosses)
    if(defect(A)===c)alts.add(tag(A.slice().sort()))
  }
  out.table.push({r,X:tag(X.slice().sort()),c,alts:[...alts],p:pR[r],b:bR[r]})
}

// Starting values for the large-order comparisons.
function certify(tag,p,q){
 const v=sub(p,q),e=checked(v)
 test(one(v)>0&&NN(e.slice(1))&&((tag==='five'&&out.bases.length<2)||e[0]>0),[tag,e])
 return {constant:one(v),projected:e[0],order:e.length-1,leastNonconstant:Math.min(...e.slice(1))}
}
for(let N=21;N<=31;N++){
 const D=cost(N),limit=Math.max(6,Math.floor((N-3)/3))
 const faces=certify('five',scale(block(5,3*N-10),63),scale(D,64))
 const short=certify('short',y(N-2-limit),D)
 const sep=N>29?null:certify('several',y(N+3-Math.floor((N+4)/3)),cost(N+5))
 test(same(Ks[0].call(best(N)),formula(best(N))),'formula')
 out.bases.push({N,limit,faces,short,order:N+5,sep})
}
// The four partitions of total cycle rank four. The first three rows of
// the theorem identify an optimal model for each component.
function component(k,m){
 if(k===1)return sub(y(m),y(1))
 if(k===2)return sub(y(m-1),plus(block(3,m),extra))
 if(k===3){
   if(m===7)return [0]
   const edges=['','0','03','013','0134','01234'][m%6]
   const t=idx(6).map(i=>Math.floor(m/6)+Number(edges.includes(String(i))))
   // One path through all vertices for 013. The opposite pairs are 03,14,25.
   const O=[[0,3],[1,4],[2,5]],V=[[0,1,2],[0,4,5],[3,1,5],[3,4,2]]
   const deficit=plus(...values(t,O.concat(V)).map(v=>y(v-1)),mul(extra,plus(...t.map(v=>y(v-1)),y(2),[-4])))
   return sub(y(m-2),deficit)
 }
 throw Error('rank')
}
for(let N=11;N<26;N++){
 const target=formula(best(N)),R=[]
 for(const h of [[1,3],[2,2],[1,1,2],[1,1,1,1]]){
   let count=0,small=Infinity
   paths(N+1-h.length,h.length,v=>{
     if(v.some((s,i)=>s<2*h[i]+1))return
     const f=v.reduce((p,m,i)=>mul(p,component(h[i],m)),[1])
     const test=certify(['separate',N,h,v],target,f)
     count++;small=Math.min(small,test.constant)
   })
   R.push([tag(h),count,count?small:null])
 }
 out.separation.push([N,R])
}
// Direct comparison for each possible length list at small orders. A single
// short cycle can certify an assignment before polynomial evaluation.
for(let N=11;N<=20;N++){
 const opt=best(N),target=formula(opt),bound=cost(N)
 const screen=idx(N-1).map(s=>{
   const v=sub(y(N-2-s),bound)
   return one(v)>0&&NN(checked(v).slice(1))
 })
 for(let h=0;h<modes.length;h++){
   const [key,core]=modes[h],cs=cycles(6,core).filter(t=>t.k===1),m=Ks[h]
   const dup=idx(9).map(i=>core.findIndex(([a,b])=>core[i].includes(a)&&core[i].includes(b)))
   let tested=0,full=0,ties=0,runner=Infinity,first=null
   paths(N,9,t=>{
     for(let j=0;j<9;j++)if(t[j]===1&&dup[j]!==j&&t[dup[j]]===1)return
     tested++
     for(let j=0;j<cs.length;j++)if(screen[add(t,cs[j].picked)])return
     const v=m.call(t)
     full++
     if(h===0)test(same(v,formula(t)),['bipartite',t])
     const diff=sub(target,v)
     test(idx(3).every(i=>!v[i]&&!target[i]),'cancellation')
     const e=checked(diff)
     test(NN(e),['unexpected',key,N,t,e])
     if(!NN(sub(target,v)))out.unshiftedFailures++
     if(!e[0]){test(same(target,v),['tie',t]);ties++}
     else runner=Math.min(runner,e[0])
     if(!first)first=t
   })
   if(first&&N<=14){
     const E=expand(6,core,first.slice())
     test(same(W(...E),m.call(first)),[N,key,first])
     if(N<=12)test(same(direct(...E),m.call(first)),[N,key,first,'all edges'])
   }
   test(ties===(h===0?[1,9,18,6,36,9,6,18,9][N%9]:h===1&&N===11?6:0),['ties',key,N,ties])
   out.tight.push([N,key,tested,full,ties,runner===Infinity?null:runner])
   out.enumerated+=tested;out.full+=full;out.shorter+=tested-full
 }
}
out.eight=trunc(formula(best(11)))
out.residual=checked(mul(neg(C0),sub(y(5),[1])))
test(same(out.residual,[210,-310,410,2652,3407,2166,792,170,20,1]),'fixed part')

// Cross-check the aggregate counts in the small-order table before printing.
const splitCount = sum(out.separation.map(([,rows]) => sum(rows.map(r => r[1]))))
const tiesByKernel = modes.map(([key]) => sum(out.tight.filter(r => r[1] === key).map(r => r[4])))
test(out.tight.length === 50 && out.separation.length === 15, 'table dimensions')
test(out.enumerated === 665942 && out.shorter === 493903 && out.full === 172039, 'single kernels')
test(splitCount === 1696, 'separated components')
test(same(tiesByKernel, [130,6,0,0,0]), 'tie counts')
console.log(JSON.stringify(out,null,2))
