'use strict'
;(()=>{
const $=s=>document.querySelector(s),$$=s=>[...document.querySelectorAll(s)]
const form=$('#finder'),box=$('#query'),area=$('#field'),limit=$('#series')
if(!form)return
const clean=s=>s.normalize('NFKD').toLowerCase()
 .replace(/[\u0300-\u036f]/g,'')
 .replace(/(?:https?:\/\/)?(?:www\.)?(?:arxiv\.org\/(?:abs|pdf)\/|doi\.org\/|hexagonmath\.org\/(?:pdf|abs)\/|zenodo\.org\/records\/)/g,' ')
 .replace(/\b(?:doi|arxiv)\s*:/g,' ').replace(/\.pdf(?:#page=\d+)?/g,' ')
 .replace(/χ\s*(?:\^?2|²)/g,' chi square ').replace(/χ/g,' chi ').replace(/ζ/g,' zeta ').replace(/ψ/g,' psi ').replace(/γ分布/g,'伽马分布')
 .replace(/(?:伽玛|伽麻)/g,'伽马').replace(/广义卡方(?:分布)?/g,' generalized chi square ').replace(/非中心卡方分布/g,'非中心卡方').replace(/卡方分布/g,'卡方').replace(/伽罗华/g,'伽罗瓦').replace(/弗罗贝尼乌斯|弗洛贝尼乌斯|弗罗贝纽斯|弗洛贝纽斯/g,' frobenius ')
 .replace(/泰特/g,' tate ').replace(/狄利克雷|迪利克雷/g,' dirichlet ').replace(/戴德金/g,' dedekind ').replace(/黎曼/g,' riemann ')
 .replace(/皮卡(?:德)?(?:数|秩)/g,' picard rank ').replace(/(?:跳跃|跃升|突增)/g,' jump ').replace(/二次形式/g,'二次型').replace(/最大质因子/g,'最大素因子')
 .replace(/高斯二次(?:多项式|型)/g,' gaussian quadratic ').replace(/(?:总变差|全变差)(?:距离)?/g,' total variation ')
 .replace(/自乘幂/g,'自乘').replace(/(?:素数|质数)竞赛/g,'prime races').replace(/非平凡零点/g,'零点').replace(/第([四五])阶矩/g,'$1阶矩')
 .replace(/阿贝尔簇/g,' abelian varieties ').replace(/例外/g,' exceptional ').replace(/有限域/g,' finite fields ')
 .replace(/[\u3400-\u9fff]+/g,w=>' '+w+' ')
 .replace(/chi[－-]squared/g,'chi square').replace(/sato[–— ‐-]tate/g,'sato tate')
 .replace(/([a-z])['’]s\b/g,'$1').replace(/(?:\bgl\(\s*(\d+)\s*\))/g,'gl$1')
 .replace(/(\d+)\s*n\s*\+\s*(\d+)/g,'$1n+$2')
 .replace(/[‐‑‒–—−_|\.,:;'’"!?()[\]{}\\⁄，。·、：？#§*=^-]+/g,' ')
 .replace(/\s+/g,' ').trim()
const records=$$('.paper-row').map(el=>{
 const key=clean(el.dataset.words+' '+el.dataset.area+' '+el.id)
 return {el,key,simple:key.replace(/ /g,''),id:el.id,source:el.dataset.source,selected:el.dataset.selected==='1',field:el.dataset.field}
})
const sections=$$('.shelf')
const skip=new Set('a an of are the and on in with what how can does do to which for when why at under has from where is as any by about paper papers arxiv doi zenodo questionmark'.split(' '))
const dictionary=[
 ['伽马','gamma'],['卡方','chi square','chi squared'],['朗兰兹','langlands','automorphic'],['狄利克雷','dirichlet'],
 ['prime races','prime ideal races','prime number races','素理想竞赛'],['零点高度','zero height','zero heights'],['最低零点','首零点','first zero','lowest zero','first zeros','lowest zeros'],
 ['导子阈值','导子界','conductor cutoff'],['gegenbauer','ultraspherical','超球'],['丢番图逼近','diophantine approximation'],
 ['gln','langlands'],['quadratic form','quadratic polynomial'],['zeta','ζ'],['正值集','positive set'],['l函数','l function'],['迹','trace'],
 ['非中心','noncentral'],['半空间深度','halfspace depth','tukey depth'],['丢番图','diophantine'],['重数一','multiplicity one'],
 ['角','angle'],['角度','angle'],['秩','rank'],['类','classes'],['问题','problem','question'],['猜想','conjecture'],['超球多项式','ultraspherical polynomials'],
 ['conjecture','conjectures'],['moment','moments'],['zéro','zero'],['tate classes','tate class'],['races','race'],['跳跃','jump'],
 ['皮卡','picard'],['曲面','surface'],['近似','approximation'],['近似关系','near relations'],['关系','relation'],['首个零点','first zero'],['零点','zero'],
 ['精确匹配','match exactly','exact matching'],['矩匹配','moment matching'],['五阶矩','fifth moment'],['估计','estimation'],['迹估计','trace estimation'],
 ['矩压缩','moment compression'],['椭圆曲线','elliptic curve'],['类域塔','class field tower'],['带限函数','bandlimited'],['优化','extremal'],
 ['分布','distribution'],['压缩','compression','compressing'],['曲线','curve'],['prime','primes'],['根基','radical'],['条件','conditional'],['无条件','unconditional']
]
const aliases=new Map()
for(const group of dictionary)for(const q of group)aliases.set(q,[...new Set([...(aliases.get(q)||[]),...group])])
const lex=[...new Set([...aliases.keys(),'高斯','均值','变号','间隙','二次型','取值','匹配','原问题','问题','分布','高斯迹估计','导子','阈值','精确','同余','交错群','数域','四阶矩','误差','多项式','素数','强','自守','零点','次数','二次','低位','临界线','权重','特征','对称幂','素数幂','维数','第一','二次扭曲','正集','符号','奇异值','符号模式','核','表示','五次','整数','近似','皮卡','极值','首零高度','狄克曼函数','例外','间隔','密度','有限群','方法','因子'])].filter(w=>/^[\u3400-\u9fff]+$/.test(w)).sort((a,b)=>b.length-a.length)
const ignoredZh=new Set(['的','了','是','个','与','和','在','有','吗','么','为','到','及','对','中','上','能','否','下','多','次','几','如何','多少','怎样','什么','是否','有没有','能否','何时','如何','哪些','可以','怎么','给定','关于','有没有','最早','最迟','哪个'])
const tokenZh=Array.from(ignoredZh).sort((a,b)=>b.length-a.length)
function pieces(t){
 if(!/^[\u3400-\u9fff]+$/.test(t)||!t)return [t]
 const result=[]
 let pending=''
 for(let i=0;i<t.length;){
   const w=lex.find(s=>t.startsWith(s,i))||tokenZh.find(s=>t.startsWith(s,i))
   if(!w){pending+=t[i++];continue}
   if(pending)result.push(pending)
   pending=''
   if(!ignoredZh.has(w))result.push(w)
   i+=w.length
 }
 if(pending)result.push(pending)
 return result.length?result:[t]
}
function optionsFor(w){
 const v=[w,...(aliases.get(w)||[])]
 if(w.length>4&&w.endsWith('s')&&!w.endsWith('ss'))v.push(w.slice(0,-1))
 if(w.endsWith('ies'))v.push(w.slice(0,-3)+'y')
 if(w==='zeros')v.push('zero')
 if(w==='zeroes')v.push('zero')
 if(w==='squared')v.push('square')
 if(w==='matching')v.push('match')
 if(w==='forms'||w==='form')v.push('polynomial')
 if(w==='polynomials'||w==='polynomial')v.push('forms')
 return [...new Set(v.map(s=>s.replace(/ /g,'')))]
}
function matchToken(r,v){
 return v.some(w=>{
  if(/^\d{1,3}$/.test(w))return r.key.split(' ').some(t=>t===w||t===w+'th'||t===w+'st'||t===w+'nd'||t===w+'rd')
  if(/^[a-z]{1,2}$/.test(w)&&w!=='l')return r.key.split(' ').includes(w)
  return r.simple.includes(w)||r.id===w
 })
}
function run(sync=true){
 const q=clean(box.value.trim().replace(/^(?:https?:\/\/yanshaoqwq\.github\.io\/gln-corollaries\/)?papers\/([a-z0-9-]+)\/(?:manuscript\.pdf|index\.html)?$/i,'$1'))
 const tokens=q.split(/\s+/).filter(w=>w&&!skip.has(w)).flatMap(pieces).map(optionsFor)
 const whole=q.replace(/ /g,'')
 let n=0,nf=0
 for(const r of records){
   let ok=(!area.value||area.value===r.field)&&(!limit.checked||r.selected)
   if(ok&&q)ok=(whole.length>=3&&(r.simple.includes(whole)||r.id===whole))||(tokens.length>0&&tokens.every(v=>matchToken(r,v)))
   r.el.hidden=!ok
   if(ok){n++;if(r.selected)nf++}
 }
 for(const s of sections){
   const count=s.querySelectorAll('.paper-row:not([hidden])').length
   s.hidden=count===0
   s.querySelector('.tally').textContent=count
 }
 $('#howmany').textContent=n+(n===1?' paper':' papers')+' · '+nf+' in the volume'
 $('#nothing').hidden=n!==0
 $('#reset').hidden=!box.value&&!area.value&&!limit.checked
 if(sync&&location.protocol.startsWith('http')){
   const u=new URL(location.href)
   u.searchParams.delete('pdf')
   for(const [k,v] of [['q',box.value.trim()],['field',area.value],['selected',limit.checked?'1':'']])if(v)u.searchParams.set(k,v);else u.searchParams.delete(k)
   if(u.hash&&u.hash!=='#browse')u.hash=''
   try{history.replaceState(null,'',u)}catch{}
 }
}
function restore(){
 const params=new URLSearchParams(location.search)
 box.value=params.get('q')||''
 area.value=params.get('field')||''
 if(area.selectedIndex<0)area.selectedIndex=0
 limit.checked=params.get('selected')==='1'||params.get('pdf')==='1'
 run(false)
 const old=records.find(r=>'#'+r.source===location.hash)
 if(old)old.el.scrollIntoView()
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
