// Tiny spreadsheet evaluator for make.fun's formula subset (SPEC v1), written from the spec text. SPDX-License-Identifier: MIT
import fs from 'node:fs';
import { join } from 'node:path';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
// Values: number|string|boolean|null (blank)|{e:code} error. A range in value position is {R:[c1,r1,c2,r2]}.
const er=(e)=>({e}),ie=(v)=>v!==null&&typeof v==='object'&&'e' in v;
const DIV=er('#DIV/0!'),VAL=er('#VALUE!'),REF=er('#REF!'),NAM=er('#NAME?'),NA=er('#N/A'),NUM=er('#NUM!'),CIRC=er('#CIRC!');
const NR=/^([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)(%)?$/;
function N(v){if(typeof v==='number')return v;if(typeof v==='boolean')return v?1:0;if(v===null)return 0;if(ie(v))return v;const m=NR.exec(v.trim());return m?(m[2]?+m[1]/100:+m[1]):VAL} // to number
function S(v){if(typeof v==='string')return v;if(v===null)return '';if(typeof v==='boolean')return v?'TRUE':'FALSE';return String(Number(v.toPrecision(15)))} // to text, 15 significant digits
function B(v){if(typeof v==='boolean')return v;if(typeof v==='number')return v!==0;if(v===null)return false;const s=v.toUpperCase();return s==='TRUE'?true:s==='FALSE'?false:VAL} // to boolean
function cmp(a,b){ // SPEC comparison order; a blank adopts the other side's type
  if(a===null)a=b===null?false:typeof b==='number'?0:typeof b==='string'?'':false;
  if(b===null)b=typeof a==='number'?0:typeof a==='string'?'':false;
  const d='number|string|boolean'.indexOf(typeof a)-'number|string|boolean'.indexOf(typeof b);
  if(d)return d<0?-1:1;
  if(typeof a==='number')return a<b?-1:a>b?1:0;
  if(typeof a==='string'){const x=a.toLowerCase(),y=b.toLowerCase();return x<y?-1:x>y?1:0}
  return a===b?0:a?1:-1;
}
const fl=Math.floor,EP=-25569; // Excel serial 0 is 1899-12-30, 25569 days before the Unix epoch; dates go through Date.UTC, which is proleptic Gregorian like the spec

// Parser: sticky tokenizer plus recursive descent, loosest level first. Percent folds to a division by 100.
const TOK=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?\d+(?::\$?[A-Z]\$?\d+)?)(?![\w.(])|([A-Za-z_][\w.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const rf=(s)=>{const t=s.replaceAll('$','');return[t.charCodeAt(0)-64,+t.slice(1)]};
function parse(src){
  const ts=[];let m;TOK.lastIndex=0;
  while(TOK.lastIndex<src.length&&(m=TOK.exec(src)))ts.push(m);
  let i=0;
  const op=(v)=>ts[i]?.[5]===v;
  const bin=(next,ops)=>()=>{let a=next();while(ts[i]&&ops.includes(ts[i][5]))a=['b',ts[i++][5],a,next()];return a};
  function prim(){
    const t=ts[i++];
    if(!t)return['l',0];
    if(t[1])return['l',+t[1]];
    if(t[2])return['l',t[2].slice(1,-1).replaceAll('""','"')];
    if(t[5]==='('){const e=cmp();i++;return e} // the inner node itself, so (A1:B2) stays a reference
    if(t[3]){const[p,q=p]=t[3].split(':').map(rf);return['g',[Math.min(p[0],q[0]),Math.min(p[1],q[1]),Math.max(p[0],q[0]),Math.max(p[1],q[1])],p===q]}
    const w=t[4].toUpperCase();
    if(!op('('))return w==='TRUE'?['l',true]:w==='FALSE'?['l',false]:['l',NAM];
    const args=[];
    for(i++;!op(')');op(',')&&i++)args.push(cmp());
    i++;
    return['f',w,args];
  }
  const un=()=>(op('-')?(i++,['u',un()]):op('+')?(i++,un()):prim()); // prefix + gives its operand unchanged
  const pct=()=>{let a=un();for(;op('%');i++)a=['b','/',a,['l',100]];return a};
  const cmp=bin(bin(bin(bin(bin(pct,['^']),['*','/']),['+','-']),['&']),['=','<>','<','>','<=','>=']);
  return cmp();
}

// One workbook. Inside evaluation an error value is thrown and caught per cell in get(), which is what makes the
// first error met the cell's value without a check after every step; get() itself always returns a plain value.
function wb(text){
  const cells=new Map(),order=[];
  for(const line of text.split('\n')){
    if(!line)continue;
    const t=line.indexOf('\t'),s=line.slice(t+1),[c,r]=rf(line.slice(0,t)),key=r*32+c,x={};
    if(s[0]==='='){x.ast=parse(s.slice(1));order.push(key)}
    else x.v=s[0]==="'"?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
    cells.set(key,x);
  }
  const busy=new Set(); // cells on the evaluation stack: reading one again is a circular reference, #CIRC!
  function get(c,r){
    const key=r*32+c,x=cells.get(key);
    if(!x)return null;
    if(!('v' in x)){
      if(busy.has(key))return CIRC;
      busy.add(key);
      let v;try{v=ev(x.ast)}catch(e){v=e}
      busy.delete(key);
      x.v=v!==null&&typeof v==='object'&&'R' in v?VAL:v;
    }
    return x.v;
  }
  const sv=(n)=>{const v=ev(n);return v!==null&&typeof v==='object'&&'R' in v?VAL:v}; // a value; a range read as #VALUE!
  const sc=(n)=>{const v=sv(n);if(ie(v))throw v;return v};
  const n2=(v)=>{const n=N(v);if(ie(n))throw n;return n};
  const b2=(v)=>{const b=B(v);if(ie(b))throw b;return b};
  const j2=(v)=>Math.trunc(n2(v));
  const fin=(x)=>(Number.isFinite(x)?x:NUM);
  const cs=(q)=>{const out=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)out.push(get(c,r));return out};
  function ng(a){if(a[0]==='g')return a[1];const t=sv(a);throw ie(t)?t:VAL} // a reference argument that is no reference
  function lk(val,list,type){ // the lookup shared by VLOOKUP and MATCH: skip blanks, errors and other types
    let f=-1;
    for(let k=0;k<list.length;k++){
      const x=list[k];
      if(x===null||ie(x)||typeof x!==typeof val)continue;
      const c=cmp(x,val);
      if(type===0){if(c===0)return k}else if(type===1){if(c<=0)f=k;else break}else if(c>=0)f=k;else break;
    }
    return f;
  }

  const M1=['SUM','AVERAGE','MIN','MAX','COUNT','CONCAT'];
  function agg(kind,args){ // the six variadic functions share one pass over their arguments, in order
    if(!args.length)return VAL;
    const nums=[];let out='';
    for(const a of args){
      if(a[0]==='g'){
        for(const v of cs(a[1])){
          if(ie(v)){if(kind!=='COUNT')throw v;continue}
          if(kind==='CONCAT')out+=S(v);else if(typeof v==='number')nums.push(v);
        }
      }else if(kind==='COUNT'){const v=sv(a);if(!ie(v)&&(typeof v==='number'||typeof v==='boolean'||(typeof v==='string'&&!ie(N(v)))))nums.push(1)}
      else{const v=sc(a);if(kind==='CONCAT')out+=S(v);else nums.push(n2(v))}
    }
    if(kind==='CONCAT')return out;
    if(kind==='COUNT')return nums.length;
    let s=0;for(const n of nums)s+=n;
    if(kind==='SUM')return fin(s);
    if(kind==='AVERAGE')return nums.length?(Number.isFinite(s)?s/nums.length:NUM):DIV;
    let best=nums.length?nums[0]:0;
    for(const n of nums)best=kind==='MIN'?Math.min(best,n):Math.max(best,n);
    return best;
  }
  const F={
    IF:(a)=>a.length<2||a.length>3?VAL:b2(sc(a[0]))?ev(a[1]):a[2]?ev(a[2]):false,
    VLOOKUP:(a)=>{
      if(a.length<3||a.length>4)return VAL;
      const v=sc(a[0]);
      if(v===null)return NA;
      const q=ng(a[1]),col=j2(sc(a[2])),approx=a[3]?b2(sc(a[3])):true;
      if(col<1)return VAL;
      if(col>q[2]-q[0]+1)return REF;
      const k=lk(v,cs([q[0],q[1],q[0],q[3]]),approx?1:0);
      return k<0?NA:get(q[0]+col-1,q[1]+k);
    },
    INDEX:(a)=>{
      if(a.length<2||a.length>3)return VAL;
      const q=ng(a[0]),h=q[3]-q[1]+1,w=q[2]-q[0]+1;
      let r,c;
      if(a[2]){r=j2(sc(a[1]));c=j2(sc(a[2]))}
      else{const x=j2(sc(a[1]));if(h===1&&w>1){r=1;c=x}else{r=x;c=1}}
      if(r<1||c<1)return VAL;
      if(r>h||c>w)return REF;
      return get(q[0]+c-1,q[1]+r-1);
    },
    MATCH:(a)=>{
      if(a.length<2||a.length>3)return VAL;
      const v=sc(a[0]);
      if(v===null)return NA;
      const q=ng(a[1]);
      if(q[3]-q[1]+1>1&&q[2]-q[0]+1>1)return NA;
      const k=lk(v,cs(q),a[2]?Math.sign(n2(sc(a[2]))):1);
      return k<0?NA:k+1;
    },
    LEFT:(a)=>side(a,1),RIGHT:(a)=>side(a,0),
    LEN:(a)=>a.length!==1?VAL:S(sc(a[0])).length,
    DATE:(a)=>{
      if(a.length!==3)return VAL;
      const p=[j2(sc(a[0])),j2(sc(a[1])),j2(sc(a[2]))];
      if(p[0]<1900||p[0]>9999)return NUM;
      const tm=p[0]*12+p[1]-1,s=Date.UTC(fl(tm/12),tm-fl(tm/12)*12,1)/864e5+p[2]-1-EP;
      return s<61||s>2958465?NUM:s;
    },
    YEAR:(a)=>part(a,0),MONTH:(a)=>part(a,1),DAY:(a)=>part(a,2),
  };
  const side=(a,left)=>{if(!a.length||a.length>2)return VAL;const s=S(sc(a[0])),n=a[1]?j2(sc(a[1])):1;if(n<0)return VAL;return left?s.slice(0,n):s.slice(Math.max(0,s.length-n))};
  const part=(a,k)=>{if(a.length!==1)return VAL;const s=fl(n2(sc(a[0])));if(s<61||s>2958465)return NUM;const d=new Date((s+EP)*864e5);return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()][k]};
  function call(name,args){if(M1.includes(name))return agg(name,args);const f=F[name];return f?f(args):NAM} // an unknown function's arguments are never evaluated
  const BO={'&':(a,b)=>S(a)+S(b),'=':(a,b)=>cmp(a,b)===0,'<>':(a,b)=>cmp(a,b)!==0,'<':(a,b)=>cmp(a,b)<0,'>':(a,b)=>cmp(a,b)>0,'<=':(a,b)=>cmp(a,b)<=0,'>=':(a,b)=>cmp(a,b)>=0,'/':(a,b)=>{const x=n2(a),y=n2(b);return y===0?DIV:fin(x/y)},'^':(a,b)=>{a=n2(a);b=n2(b);if(a===0)return b===0?NUM:b<0?DIV:0;return fin(Math.pow(a,b))},'+':(a,b)=>fin(n2(a)+n2(b)),'-':(a,b)=>fin(n2(a)-n2(b)),'*':(a,b)=>fin(n2(a)*n2(b))};
  function ev(n){
    const k=n[0];
    if(k==='l')return n[1];
    if(k==='g')return n[2]?get(n[1][0],n[1][1]):{R:n[1]};
    if(k==='u'){const num=n2(sc(n[1]));return num===0?0:-num}
    if(k==='f')return call(n[1],n[2]);
    return BO[n[1]](sc(n[2]),sc(n[3]));
  }
  const fmt=(v)=>(v===null?'0':typeof v==='number'?(v===0?'0':String(v)):typeof v==='string'?JSON.stringify(v):typeof v==='boolean'?(v?'TRUE':'FALSE'):v.e);
  return order.map((key)=>{const c=key%32,r=(key-c)/32;return`${String.fromCharCode(64+c)}${r}\t${fmt(get(c,r))}\n`}).join('');
}
for(const id of fs.readdirSync(I).sort()){
  fs.mkdirSync(join(O,id),{recursive:true});
  fs.writeFileSync(join(O,id,'values.txt'),wb(fs.readFileSync(join(I,id,'workbook.txt'),'utf8')));
}
