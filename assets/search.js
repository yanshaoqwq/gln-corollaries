'use strict'
;(()=>{
const $=s=>document.querySelector(s), $$=s=>[...document.querySelectorAll(s)]
const form=$('#finder'),box=$('#query'),area=$('#field'),limit=$('#series')
if(!form)return
const clean=s=>s.normalize('NFKD').toLowerCase().replace(/[\u0300-\u036f]/g,'').replace(/ζ/g,' zeta ').replace(/χ/g,' chi ').replace(/[‐‑‒–—−_/|.,:;'"!?()[\]{}\\⁄，。·、：？-]+/g,' ').replace(/([a-z])([0-9])/g,'$1 $2').replace(/([0-9])([a-z])/g,'$1 $2').replace(/\s+/g,' ').trim()
const records=$$('.paper-row').map(el=>{const key=clean(el.textContent+' '+el.dataset.words+' '+el.dataset.area);return {el,key,simple:key.replace(/ /g,''),id:el.id.toLowerCase(),selected:el.dataset.selected==='1',field:el.dataset.field}})
const sections=$$('.shelf')
const aliases=new Map([['泰特','tate'],['伽玛','伽马'],['弗罗贝尼乌斯','frobenius'],['伽罗华','伽罗瓦'],['狄利克雷','dirichlet'],['勒让德','legendre'],['γ分布','伽马分布'],['l函数','l functions'],['gln','langlands'],['广义卡方','generalized chi square']])
function optionsFor(t){
 let v=[t]
 if(['高斯二次型','高斯二次多项式','高斯二次形式'].includes(t))v.push('高斯二次型','高斯二次多项式','gaussian quadratic')
 if(t==='卡方分布')v.push('chi square')
 if(t==='素数竞赛')v.push('prime races','prime ideal races')
 if(t==='狄利克雷l函数')v.push('dirichlet l functions')
 if(t==='黎曼猜想')v.push('riemann hypothesis','grh')
 if(t==='零点高度')v.push('zero height','zero heights')
 if(t==='伽马分布')v.push('gamma sums','gamma distribution')
 if(t==='丢番图逼近')v.push('diophantine approximation')
 if(t==='gegenbauer')v.push('ultraspherical')
 if(t==='langlands')v.push('automorphic','artin reciprocity')
 if(t==='χ²'||t==='χ2')v.push('chi square')
 if(t.length>4&&t.endsWith('s'))v.push(t.slice(0,-1))
 if(t.endsWith('ies'))v.push(t.slice(0,-3)+'y')
 for(const [a,b] of aliases)if(t.includes(a))v.push(t.replace(a,b))
 return v.map(w=>w.replace(/ /g,''))
}
function run(sync=true){
 let n=0
 const q=clean(box.value)
 const words=q.split(/\s+/).filter(w=>w&&!['a','an','the','is','of','are','and','on','in','with','what','how','can','does','do','to','which','for','when','why','at','under','has','where'].includes(w)).map(optionsFor)
 let nf=0
 for(const {el,key,simple,id,selected,field} of records){
   let ok=(!area.value||area.value===field)&&(!limit.checked||selected)&&words.every(v=>v.some(w=>simple.includes(w)||id===w))
   el.hidden=!ok
   if(ok){n++;if(selected)nf++}
 }
 for(const s of sections){
   const count=s.querySelectorAll('.paper-row:not([hidden])').length
   s.hidden=count===0
   s.querySelector('.tally').textContent=count
 }
 $('#howmany').textContent=n+(n===1?' paper':' papers')+' · '+nf+' with PDF'
 $('#nothing').hidden=n!==0
 $('#reset').hidden=!box.value&&!area.value&&!limit.checked
 if(sync){
  const u=new URL(location.href)
  for(const [k,v] of [['q',box.value.trim()],['field',area.value],['pdf',limit.checked?'1':'']])if(v)u.searchParams.set(k,v);else u.searchParams.delete(k)
  if(u.hash&&u.hash!=='#browse')u.hash=''
  if(location.protocol.startsWith('http'))history.replaceState(null,'',u)
 }
}
function restore(){
 const params=new URLSearchParams(location.search)
 box.value=params.get('q')||''
 area.value=params.get('field')||''
 if(area.selectedIndex<0)area.selectedIndex=0
 limit.checked=params.get('pdf')==='1'
 run(false)
}
form.addEventListener('submit',e=>{e.preventDefault();run()})
box.addEventListener('input',()=>run())
area.addEventListener('change',()=>run())
limit.addEventListener('change',()=>run())
for(const e of $$('[data-reset]'))e.addEventListener('click',()=>{box.value='';area.value='';limit.checked=false;run();box.focus()})
for(const e of $$('[data-example]'))e.addEventListener('click',event=>{event.preventDefault();box.value=e.dataset.example;area.value='';limit.checked=false;run();box.focus()})
window.addEventListener('popstate',restore)
document.addEventListener('keydown',e=>{if(e.key==='/'&&!e.metaKey&&!e.ctrlKey&&!e.altKey&&!/INPUT|SELECT|TEXTAREA/.test(e.target.tagName)){e.preventDefault();box.focus()}})
restore()
document.documentElement.classList.add('enabled')
})()

