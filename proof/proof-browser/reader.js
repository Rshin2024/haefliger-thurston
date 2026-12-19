(() => {
'use strict';
const $=id=>document.getElementById(id);
const {files,nodes,summary,route,shortcuts,bodies,order}=JSON.parse($('record-data').textContent);
const fmt=n=>n.toLocaleString('en-US');
const quantity=(n,noun)=>fmt(n)+' '+noun+(n===1?'':'s');
const brief=n=>n.replace(/^HaefligerThurston\./,'');
const nameMap=new Map(files.map(([name],i)=>[name,i]));
const recordMap=new Map(nodes.map(([name],i)=>[name,i]));
const local=files.map(()=>[]), users=files.map(()=>[]), usedBy=nodes.map(()=>[]);
for(let i=0;i<nodes.length;i++){
  local[nodes[i][1]].push(i);
  for(const e of nodes[i][5]) usedBy[Math.floor(e/8)].push(i);
}
files.forEach((m,id)=>m[3].forEach(v=>users[v].push(id)));
for(const a of local) a.sort((i,j)=>(nodes[i][2]||1e8)-(nodes[j][2]||1e8)||nodes[i][0].localeCompare(nodes[j][0]));
const stops=route.filter(r=>r.length>1);
const isLocal=n=>n<order.length;
const stopIndex=new Map(stops.map((r,k)=>[nameMap.get(r[0]),k]));
const represented=local.map(list=>list.filter(isLocal).length);
const scopeName=n=>!isLocal(n)?'Source only':nodes[n][7]===-2?'Extension':nodes[n][8]===-2?'Connectivity':'Both results';
const stories=new Map(route.filter(a=>a.length>1).map(a=>[nameMap.get(a[0]),a]));
const BROWSE=n=>'#m='+encodeURIComponent(files[n][0]);
const LINK=n=>'#d='+encodeURIComponent(nodes[n][0]);
const count=fmt(files.length)+' Lean files';
const element=(name,cls,text)=>{
  const a=document.createElement(name);
  if(cls)a.className=cls;
  if(text!=null)a.textContent=text;
  return a;
};
function link(href,label,cls=''){
  const a=element('a',cls,label);a.href=href;return a;
}
function button(label,fn){
  const b=element('button','',label);b.type='button';b.addEventListener('click',fn);return b;
}

function renderOutline(){
  const jump=element('select');jump.id='jump';
  jump.setAttribute('aria-label','Reading order');
  jump.addEventListener('change',()=>{
    if(jump.value==='index')openIndex();
    else if(!jump.value || jump.value===location.hash)reader();
    else location.hash=jump.value;
  });
  $('outline').before(jump);
  jump.append(new Option('Reading order',''),new Option('All files · '+fmt(files.length),'index'));
  let n=0;
  for(const section of route){
    if(section.length===1){
      $('outline').append(element('div','navhead',section[0]));continue;
    }
    const [mod,title,root]=section,id=nameMap.get(mod);
    if(id===undefined) throw Error('Missing module '+mod);
    const d=recordMap.get(root);
    const a=link(d===undefined ? BROWSE(id) : LINK(d),'');
    a.dataset.file=id;
    a.append(element('span','',String(++n).padStart(2,'0')),document.createTextNode(title));
    $('outline').append(a);jump.append(new Option(a.textContent.slice(0,2)+'   '+title,a.hash));
  }
  $('guide-info').textContent=count+' · '+fmt(summary.lines)+' lines. Press / to search every source.';
  $('preview').hidden=!summary.preview;
  const details=$('auditdata');
  if(summary.preview){
    details.append(element('p','warning','Preview only. The dependency tables precede kernel replay. This copy carries no replay result.'));
  }else{
    details.append(element('p','','The accompanying audit reports a successful replay of '+fmt(summary.graph_size)+' distinct declarations, including library dependencies, in an empty Lean kernel environment at trust level zero. It checks the endpoint types before and after replay. Both closures use propext, Classical.choice and Quot.sound.'));
    for(let k=0;k<2;k++){
      const [root,title,reached]=summary.roots[k];
      const p=element('p','auditrow');
      p.append(link(LINK(root),title),document.createTextNode(' · '+fmt(summary.replay_counts[k])+' declarations, including '+fmt(reached)+' in the project.'));
      details.append(p);
    }
  }
  details.append(element('p','',fmt(summary.lines)+' lines in '+count+'. The two roots together reach '+fmt(summary.project_nodes)+' declarations across '+fmt(summary.proof_files)+' project files. Lean supplies locations for '+fmt(summary.located)+' of these declarations.'));
  if(summary.mismatches){
    details.append(element('p','warning','The source files match the audit. Compiler positions come from another build for '+quantity(summary.mismatches,'file')+'.'));
  }
  details.append(element('p','','This page indexes the source and report. To rerun verification, use the separate tools provided in the package.'),
    element('p','small','Lean '+summary.lean+' · mathlib '+summary.mathlib),
    element('p','small','Source tree SHA-256 · '+summary.source_tree));
}
function waypoints(mod,d){
  const nav=$('steps'),links=$('shortcuts');
  nav.replaceChildren();links.replaceChildren();
  const index=stopIndex.get(mod);
  if(index===undefined)return;
  for(const off of [-1,1]){
    const stop=stops[index+off];
    if(!stop)continue;
    const a=link(LINK(recordMap.get(stop[2])),off<0?'←':'→');
    a.title=(off<0?'Previous · ':'Next · ')+stop[1];
    a.setAttribute('aria-label',a.title);
    nav.append(a);
  }
  const items=shortcuts[files[mod][0]]||[];
  for(const [label,decl] of items){
    const n=recordMap.get(decl), a=link(LINK(n),label);
    a.title=decl+' · '+scopeName(n);
    if(n===d)a.setAttribute('aria-current','location');
    links.append(a);
  }
}
function sublist(title,rows,render,visible=false,limit=12){
  if(!rows.length)return;
  const q=element('details');q.open=visible;
  const top=element('summary','',title+' ('+fmt(rows.length)+')');
  const list=element('ul','details-list');
  let last=0;
  const More=button('Show more',()=>add(32));
  More.className='show-more';
  q.append(top,list,More);$('info').append(q);
  function add(n){
    const end=Math.min(last+n,rows.length);
    for(;last<end;last++){
      const li=element('li');li.append(render(rows[last]));list.append(li);
    }
    More.hidden=(last===rows.length);
  }
  add(limit);
}

const tags=['','Type','Body','Type + body','Structural','Type + structural','Body + structural','All three'];
function pathFor(start,slot,bodiesOnly=false){
  let at=start;
  const trail=[];
  while(at>=0){
    trail.push(at);
    at=bodiesOnly?bodies[slot][at]:nodes[at][7+slot];
    if(trail.length>order.length)throw Error('Cycle in path');
  }
  return trail.reverse();
}
function showPath(title,ids,body){
  const q=element('details'),ol=element('ol','crumbs');
  const length=ids.length-1;
  const count=length+(length===1?' step':' steps');
  q.append(element('summary','',title+(body?' body path':' path')+' ('+count+')'),ol);
  for(const [k,v] of ids.entries()){
    const li=element('li'),a=link(LINK(v),brief(nodes[v][0]));
    a.title=nodes[v][0]+' · '+files[nodes[v][1]][0]+'.lean';
    const edge=k===0?0:nodes[ids[k-1]][5].find(e=>Math.floor(e/8)===v);
    a.append(element('span','mod-chip',files[nodes[v][1]][0]+' · '+(k===0?'Start':tags[edge%8])));
    li.append(a);ol.append(li);
  }
  $('info').append(q);
}
function fullName(name){
  const el=element('span','proof-name');
  name.split('.').forEach((s,i)=>{
    if(i)el.append(document.createTextNode('.'),element('wbr'));
    el.append(document.createTextNode(s));
  });
  return el;
}
function evidence(n,mod){
  const info=$('info');
  info.replaceChildren();
  if(n!==undefined){
    const [name,_,line,kind,span,edges,other]=nodes[n];
    const chip=element('span','scope'+(isLocal(n)?'':' extra'),scopeName(n));
    info.append(element('h2','',name.split('.').at(-1)),fullName(name),chip);
    const identified=isLocal(n)?kind.slice(0,1).toUpperCase()+kind.slice(1)+' · node '+order[n]:'Compiler position';
    info.append(element('p','position',identified+(line?' · line '+line:' · module view')));
    if(!isLocal(n)){
      info.append(element('p','small','This declaration lies outside the two dependency closures. Its source is available here.'));
    }else{
      const outgoing=edges.map(e=>[Math.floor(e/8),e%8]).sort((a,b)=>
        (nodes[a[0]][2]===0)-(nodes[b[0]][2]===0)||nodes[a[0]][0].localeCompare(nodes[b[0]][0]));
      const build=(v,tag)=>{
        const a=link(LINK(v),brief(nodes[v][0]));
        a.title=nodes[v][0];
        a.append(element('span','mod-chip',files[nodes[v][1]][0]+' · '+tag));return a;
      };
      sublist('Direct project references',outgoing,v=>build(v[0],tags[v[1]]),true,6);
      if(other>0)info.append(element('p','small',fmt(other)+(other===1?' direct library reference.':' direct library references.')));
      sublist('Referenced by',usedBy[n],v=>build(v,nodes[v][3]));
      for(const [slot,[root,title]] of summary.roots.entries()){
        if(nodes[n][7+slot]===-2)continue;
        if(n===root){
          info.append(element('p','proot',(slot<2?'Audit root':'Reading anchor')+' · '+title));
          continue;
        }
        const ids=pathFor(n,slot);
        showPath(title,ids,false);
        if(slot<2 && bodies[slot][n]!==-2){
          const values=pathFor(n,slot,true);
          if(values.length!==ids.length || values.some((v,i)=>v!==ids[i]))showPath(title,values,true);
          else info.lastChild.append(element('p','small','Every step also follows a body reference.'));
        }
      }
    }
  }else{
    info.append(element('h2','',files[mod][0]),element('p','',fmt(files[mod][1].trimEnd().split('\n').length)+' lines of Lean'));
    info.append(element('p','',represented[mod]?
      quantity(represented[mod],'project record')+' in the graph.':'This file has no declarations in the two dependency closures.'));
  }
  const visible=local[mod].filter(v=>nodes[v][2]);
  const unseen=local[mod].filter(v=>!nodes[v][2]);
  function nameEntry(v){
    const a=link(LINK(v),'',n===v?'current':'');
    if(nodes[v][2])a.append(element('b','',String(nodes[v][2])));
    a.append(document.createTextNode(brief(nodes[v][0])));
    a.title=nodes[v][0]+' · '+scopeName(v);
    if(!isLocal(v))a.append(element('span','mod-chip','Source only'));
    return a;
  }
  sublist('Declarations in this file',visible,nameEntry,n===undefined);
  sublist('Records without positions',unseen,nameEntry);
  sublist('Local imports',files[mod][3],v=>link(BROWSE(v),files[v][0]),n===undefined&&!visible.length);
  sublist('Imported by',users[mod],v=>link(BROWSE(v),files[v][0]));
  sublist('Library imports',files[mod][4],v=>element('span','proof-name',v));
  $('trace').scrollTop=0;
}

function highlighted(s,block){
  const fragment=document.createDocumentFragment();
  const words=/\/-|--|-\/|"(?:[^"\\]|\\.)*"|\b(?:import|open|namespace|end|noncomputable|section|scoped|private|structure|theorem|lemma|def|example|abbrev|class|inductive|where|variable|variables|omit|include|match|with|have|show|exact|from|by|rw|at|let|fun|apply|simp|constructor|case|rintro|intro|obtain|using|change|refine|simp_rw|calc|cases|funext|if|then|else|deriving|suffices|classical|Type|Prop|Fin)\b|[ℕℤℝ]/g;
  let ptr=0,dec=false;
  const put=(text,cls='')=>{
    if(!text)return;
    if(dec&&!block.depth){
      const match=text.match(/^(\s+)([^\s({[:]+)/);
      if(match){
        fragment.append(document.createTextNode(match[1]),element('span','dec',match[2]));
        text=text.substring(match[0].length);dec=false;
      }
    }
    if(text)fragment.append(cls?element('span',cls,text):document.createTextNode(text));
  };
  for(const m of s.matchAll(words)){
    let w=m[0];put(s.slice(ptr,m.index),block.depth?'cm':'');ptr=m.index+w.length;
    if(w==='/-'){block.depth++;put(w,'cm');continue;}
    if(block.depth){
      put(w,'cm');if(w==='-/')block.depth--;continue;
    }
    if(w==='--'){put(s.slice(m.index),'cm');ptr=s.length;break;}
    if(w.startsWith('"'))put(w,'typ');
    else if(['Type','Prop','Fin','ℕ','ℤ','ℝ'].includes(w))put(w,'typ');
    else put(w,'kw');
    dec=['structure','def','lemma','theorem','abbrev','inductive','class'].includes(w);
  }
  put(s.slice(ptr),block.depth?'cm':'');
  return fragment;
}

let current=-1;
const sourceText=i=>files[i][1];
function centerSelection(){
  const code=$('code'),focus=code.querySelector('.focus');
  if(innerWidth<=1080){
    const top=code.getBoundingClientRect().top+scrollY;
    code.style.maxHeight=Math.floor(Math.max(255,Math.min(innerHeight*.68,innerHeight-top-18)))+'px';
  }else code.style.removeProperty('max-height');
  code.scrollTop=0;
  if(focus){
    const delta=focus.getBoundingClientRect().top-code.getBoundingClientRect().top;
    code.scrollTop=Math.max(0,delta-Math.min(innerWidth<=740?49:108,code.clientHeight/3));
  }
}
let previousWidth=innerWidth,waitResize;
window.addEventListener('resize',()=>{
  if(previousWidth===innerWidth && innerWidth<=740)return;
  previousWidth=innerWidth;
  clearTimeout(waitResize);
  waitResize=setTimeout(()=>{
    if(!$('source-view').hidden && $('code').querySelector('.focus'))centerSelection();
  },90);
});
function reader(){
  clearTimeout(queryID);
  const args=new URLSearchParams(location.hash.slice(1));
  let d=recordMap.get(args.get('d'));
  let mod=d===undefined?nameMap.get(args.get('m')):nodes[d][1];
  if(mod===undefined){
    if(location.hash)alertUser('Unknown selection. Showing the question.');
    d=recordMap.get('PlainHaefliger.Question');mod=nodes[d][1];
  }
  let line=d===undefined ? Number(args.get('l'))||0 : nodes[d][2];
  $('find').value='';$('search-view').hidden=true;$('source-view').hidden=false;
  current=mod;
  $('trace').hidden=false;
  waypoints(mod,d);
  const [name,source,sha]=files[mod],story=stories.get(mod);
  const title=story?story[1]:name;
  $('stage').textContent=story?'Reading order  /  '+String(1+stopIndex.get(mod)).padStart(2,'0')+' of '+stops.length:'Lean source';
  if(d!==undefined && !isLocal(d))$('stage').append(element('span','source-mark',' · Source only'));
  $('name').textContent=title;
  $('filename').textContent=name+'.lean';
  $('intro').textContent=story ? story[3] :
    (d===undefined ? 'Source module in the smooth Haefliger–Thurston proof.' : brief(nodes[d][0]));
  $('hash').textContent=sha;
  document.title=title+' · Haefliger–Thurston';
  const atLine=new Map();
  const relation=d!==undefined?nodes[d][4]:[];
  for(const v of local[mod]){
    const l=nodes[v][2];if(!l)continue;
    const prev=atLine.get(l);
    if(prev===undefined || nodes[v][0].length<nodes[prev][0].length)atLine.set(l,v);
  }
  if(d!==undefined&&line)atLine.set(line,d);
  let block={depth:0};
  const rows=document.createDocumentFragment();
  source.replace(/\n$/,'').split('\n').forEach((s,k)=>{
    const l=k+1, v=atLine.get(l);
    const near=relation.length && l>=relation[0] && l<=relation[1] && relation[1]-relation[0]<=100;
    const row=element('div','src'+(l===line?' focus':near?' selected-block':''));
    const label=v==null?element('span','ln',String(l)):link(LINK(v),String(l),'ln');
    if(v!=null)label.setAttribute('aria-label','Show proof data for '+nodes[v][0]);
    const cell=element('code','line');
    cell.append(highlighted(s,block));
    if(cell.textContent!==s)throw Error('Source display mismatch in '+name+' at '+l);
    row.append(label,cell);rows.append(row);
  });
  $('code').replaceChildren(rows);
  centerSelection();
  for(const a of $('outline').querySelectorAll('a')){
    if(+a.dataset.file===mod)a.setAttribute('aria-current','page');
    else a.removeAttribute('aria-current');
  }
  $('jump').value=$('outline').querySelector('a[aria-current="page"]')?.hash||'';
  const navHit=$('outline').querySelector('a[aria-current="page"]');
  if(navHit && innerWidth>740){
    const box=document.querySelector('.outline'), a=box.getBoundingClientRect(), b=navHit.getBoundingClientRect();
    if(b.top<a.top+12 || b.bottom>a.bottom-12)box.scrollTop+=b.top-a.top-a.height/3;
  }
  evidence(d,mod);
  document.querySelector('main').scrollTop=0;
  if(innerWidth<=1080 && scrollY>0)window.scrollTo(0,0);
}
function alertUser(message){
  $('feedback').textContent=message;
  clearTimeout(alertUser.last);alertUser.last=setTimeout(()=>$('feedback').textContent='',2200);
}

let queryID;
const moduleNames=files.map(x=>x[0].toLowerCase());
const names=nodes.map(x=>x[0].toLowerCase());
const foldedFiles=[];
const initials=[...new Set(files.map(f=>f[0][0].toUpperCase()))].sort();
function openIndex(){
  clearTimeout(queryID);
  $('find').value='.lean';
  search();
  if(innerWidth<=1080)window.scrollTo(0,0);
}
$('open-index').addEventListener('click',openIndex);
function search(initial=''){
  const query=$('find').value.trim().toLowerCase();
  if(!query){reader();return;}
  const all=query==='.lean';
  $('letters').replaceChildren();$('letters').hidden=!all;
  if(all){
    $('jump').value='index';
    for(const label of ['',...initials]){
      const b=button(label||'All',()=>search(label));
      b.setAttribute('aria-pressed',label===initial?'true':'false');
      $('letters').append(b);
    }
  }
  let found=[], matched=new Set();
  const f=files.length;
  const add=(key,category,url,title,excerpt)=>{
    if(matched.has(key))return;
    matched.add(key);
    found.push([category,url,title,excerpt]);
  };
  for(let i=0;i<files.length;i++){
    const m=moduleNames[i];
    if(all?(!initial || files[i][0][0].toUpperCase()===initial):m.includes(query)||m+'.lean'===query){
      add(i,m===query||m+'.lean'===query?0:m.startsWith(query)?2:4,BROWSE(i),files[i][0]+'.lean','Module · '+quantity(represented[i],'graph record')+' · '+quantity(local[i].filter(v=>nodes[v][2]).length,'position'));
    }
  }
  if(!all)for(let j=0;j<nodes.length;j++){
    const m=names[j];
    if(!m.includes(query))continue;
    const item=nodes[j];
    add(j+f,m===query||m.endsWith('.'+query)?1:item[2]?3:5,LINK(j),brief(item[0]),
      (isLocal(j)?item[3]+' · ':'')+scopeName(j)+' · '+files[item[1]][0]+'.lean'+(item[2]?' · line '+item[2]:''));
  }
  if(!all && query.length>=2){
    for(let i=0;i<files.length;i++){
      if(matched.has(i))continue;
      const src=sourceText(i);
      if(foldedFiles[i]===undefined)foldedFiles[i]=src.toLowerCase();
      const pos=foldedFiles[i].indexOf(query);
      if(pos<0)continue;
      const before=src.slice(0,pos).split('\n').length;
      const end=src.indexOf('\n',pos+query.length);
      const excerpt=src.slice(src.lastIndexOf('\n',pos)+1,end<0?src.length:end).trim();
      add(i,6,BROWSE(i)+'&l='+before,files[i][0]+'.lean · '+before,excerpt.slice(0,180));
    }
  }
  if(!all)found.sort((a,b)=>a[0]-b[0]||a[2].length-b[2].length);
  $('search-view').querySelector('h1').textContent=all?'All files':'Matches';
  $('search-view').hidden=false;$('source-view').hidden=true;$('trace').hidden=true;
  $('query-status').textContent=all?quantity(found.length,'file')+(initial?' beginning with '+initial:'')+' · Alphabetical order':found.length?quantity(found.length,'result')+' · Modules, declarations and first matching lines':'No matches. Try a shorter name or phrase.';
  const target=$('results');
  target.replaceChildren();
  let from=0;
  const show=button('Show more',addPage);
  function addPage(){
    show.remove();
    const end=Math.min(from+60,found.length);
    for(;from<end;from++){
      const [category,dest,text,detail]=found[from];
      const a=link(dest,'','result');
      a.append(element('b','',text),element('span','',detail));
      target.append(a);
    }
    if(from<found.length)target.append(show);
  }
  addPage();document.querySelector('main').scrollTop=0;
}

$('find').addEventListener('input',()=>{
  clearTimeout(queryID);queryID=setTimeout(search,120);
});
$('find').addEventListener('keydown',e=>{
  if(e.key==='Enter' && $('find').value.trim()){
    e.preventDefault();clearTimeout(queryID);search();
    $('results').querySelector('a')?.click();
  }
});
$('close-search').addEventListener('click',reader);
$('to-trace').addEventListener('click',()=>{
  $('trace').focus({preventScroll:true});$('trace').scrollIntoView({block:'start'});
});
$('to-source').addEventListener('click',()=>{
  $('code').focus({preventScroll:true});$('source-view').scrollIntoView({block:'start'});
});
$('about').addEventListener('click',()=>$('details').showModal());
$('dismiss').addEventListener('click',()=>$('details').close());
document.addEventListener('click',e=>{
  const a=e.target.closest('a');
  if(!a||!a.hash||e.ctrlKey||e.metaKey||e.altKey||e.shiftKey)return;
  if($('details').open)$('details').close();
  clearTimeout(queryID);
  if(a.hash===location.hash){e.preventDefault();reader();}
});
document.addEventListener('keydown',e=>{
  if($('details').open)return;
  if(e.key==='/'&&document.activeElement!==$('find')&&!e.ctrlKey&&!e.metaKey){e.preventDefault();$('find').focus();$('find').select();}
  if(e.key==='Escape'&&(!$('search-view').hidden || document.activeElement===$('find'))){e.preventDefault();reader();$('find').blur();}
});
$('copy').addEventListener('click',async()=>{
  const text=sourceText(current);
  try{await navigator.clipboard.writeText(text);alertUser('Source copied');}
  catch(e){
    const box=element('textarea','sr');box.value=text;document.body.append(box);box.select();
    let ok=false;
    try{ok=document.execCommand('copy');}catch{}
    box.remove();alertUser(ok?'Source copied':'Clipboard unavailable. Use Save .lean.');
  }
});
$('save').addEventListener('click',()=>{
  const url=URL.createObjectURL(new Blob([sourceText(current)],{type:'text/plain;charset=utf-8'}));
  const a=link(url,'');a.download=files[current][0]+'.lean';
  document.body.append(a);a.click();a.remove();
  setTimeout(()=>URL.revokeObjectURL(url),2000);
});
window.addEventListener('hashchange',reader);
renderOutline();
reader();
})();
