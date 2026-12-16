// абзац к абзацу: выбросы по длине и по числу предложений, имён, чисел, отрицаний
const fs=require('fs');const E='site/quartz/content-en/',R='site/quartz/content/';
for(const p of process.argv.slice(2)){const e=fs.readFileSync(E+p,'utf8').replace(/\r\n/g,'\n');const src=(e.match(/^translationOf:\s*"?(.*?)"?\s*$/m)||[])[1];const r=fs.readFileSync(R+src,'utf8').replace(/\r\n/g,'\n');
 const par=t=>t.replace(/^---\n[\s\S]*?\n---\n/,'').split(/\n\n+/).filter(x=>x.trim()).map(x=>x.replace(/\s+/g,' '));
 const a=par(r),b=par(e);if(a.length!==b.length){console.log('!! абзацы',p);continue}
 const rat=a.map((x,i)=>b[i].length/x.length).filter((_,i)=>a[i].length>120).sort((x,y)=>x-y),med=rat[rat.length>>1];
 const sent=t=>(t.replace(/`[^`]*`|\$[^$]*\$/g,'X').match(/[.!?…](?=["”»)*\]]*(\s|$))/g)||[]).length;
 const names=t=>(t.match(/`[^`]+`/g)||[]).map(x=>x.replace(/\s/g,'')).sort().join();
 console.log('==',p.slice(-45),'медиана',med.toFixed(2));
 a.forEach((x,i)=>{const y=b[i];const q=y.length/x.length/med,ds=sent(y)-sent(x);if(/^\[\^/.test(x)&&x.length>6000)return;
  if((x.length>160&&(q<0.78||q>1.3))||Math.abs(ds)>=3||names(x)!==names(y)&&!/^\|/.test(x))console.log(' ¶'+i,'отн',q.toFixed(2),'предл',sent(x),sent(y),names(x)!==names(y)?'ИМЕНА':'','|',x.slice(0,70),'|',y.slice(0,70))})}
