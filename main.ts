import{readFileSync,readdirSync,mkdirSync,writeFileSync}from"node:fs";
const I=process.env.MAKEFUN_INPUT_DIR??"/input",O=process.env.MAKEFUN_OUTPUT_DIR??"/output";
let S={L:0,k:0};
function sc(L,k){if(L>S.L||k>S.k){S.L=Math.max(L,S.L);S.k=Math.max(k,S.k);S.a=new Int32Array(S.L+1);S.b=new Int32Array(S.L+1);S.f=new Uint8Array((S.k+1)*(S.L+1));S.g=new Uint8Array((S.k+1)*(S.L+2));S.m=new Int32Array(S.L+1)}}
function sl(l,c,o){
const L=l.length,k=c.length;sc(L,k);
const{a,b,f,g,m}=S;
a[0]=0;b[0]=0;
for(let i=0;i<L;i++){a[i+1]=a[i]+(l[i]===2?1:0);b[i+1]=b[i]+(l[i]===1?1:0)}
const W=L+1;
for(let i=0;i<=L;i++)f[i]=b[i]===0?1:0;
for(let j=1;j<=k;j++)f[j*W]=0;
for(let j=1;j<=k;j++){
const n=c[j-1],B=j*W,P=(j-1)*W;
for(let i=1;i<=L;i++){
let q=l[i-1]!==1&&f[B+i-1]===1;
const s=i-n;
if(!q&&s>=0&&a[i]-a[s]===0)q=j===1?f[s]===1:s>=1&&l[s-1]!==1&&f[P+s-1]===1;
f[B+i]=q?1:0}}
if(f[k*W+L]!==1)return false;
const W2=L+2;
for(let i=0;i<=L;i++)g[k*W2+i]=b[L]-b[i]===0?1:0;
for(let j=0;j<=k;j++){g[j*W2+L]=0;g[j*W2+L+1]=0}
g[k*W2+L]=1;
for(let j=k-1;j>=0;j--){
const n=c[j],B=j*W2,N=(j+1)*W2;
for(let i=L-1;i>=0;i--){
let q=l[i]!==1&&g[B+i+1]===1;
const e=i+n;
if(!q&&e<=L&&a[e]-a[i]===0)q=j===k-1?g[k*W2+e]===1:e<L&&l[e]!==1&&g[N+e+1]===1;
g[B+i]=q?1:0}}
for(let i=0;i<=L;i++)m[i]=0;
for(let j=0;j<k;j++){
const n=c[j];
for(let s=0;s+n<=L;s++){
if(a[s+n]-a[s]!==0)continue;
const z=j===0?f[s]===1:s>=1&&l[s-1]!==1&&f[j*W+s-1]===1;
if(!z)continue;
const e=s+n;
const r=j===k-1?g[k*W2+e]===1:e<L&&l[e]!==1&&g[(j+1)*W2+e+1]===1;
if(!r)continue;
m[s]++;m[e]--}}
let r=0;
for(let q=0;q<L;q++){
r+=m[q];
const d=r>0;
let e=false;
if(l[q]!==1)for(let j=0;j<=k;j++)if(f[j*W+q]===1&&g[j*W2+q+1]===1){e=true;break}
if(!d&&!e)return false;
o[q]=d&&e?0:d?1:2}
return true}
let B={n:0};
function lb(n){if(n>B.n){B.n=n;B.a=new Int8Array(n);B.b=new Int8Array(n);B.c=new Int8Array(n);B.d=new Int8Array(n)}}
function ls(p,g,b,dr=-1,dc=-1){
const{W,H,rows,cols}=p;lb(Math.max(W,H));
const rd=new Uint8Array(H),cd=new Uint8Array(W);
if(dr<0){rd.fill(1);cd.fill(1)}else{rd[dr]=1;cd[dc]=1}
let w=0;
for(let mo=true;mo;){
mo=false;
for(let y=0;y<H;y++){
if(!rd[y])continue;
rd[y]=0;
for(let x=0;x<W;x++)B.a[x]=g[y*W+x];
if(++w>b)return{status:"stuck",work:w};
if(!sl(B.a.subarray(0,W),rows[y],B.b.subarray(0,W)))return{status:"contra",work:w};
for(let x=0;x<W;x++)if(B.b[x]!==B.a[x]){g[y*W+x]=B.b[x];cd[x]=1;mo=true}}
for(let x=0;x<W;x++){
if(!cd[x])continue;
cd[x]=0;
for(let y=0;y<H;y++)B.c[y]=g[y*W+x];
if(++w>b)return{status:"stuck",work:w};
if(!sl(B.c.subarray(0,H),cols[x],B.d.subarray(0,H)))return{status:"contra",work:w};
for(let y=0;y<H;y++)if(B.d[y]!==B.c[y]){g[y*W+x]=B.d[y];rd[y]=1;mo=true}}}
for(let i=0;i<g.length;i++)if(g[i]===0)return{status:"stuck",work:w};
return{status:"solved",work:w}}
function tr(p,g,e,v,b){
const h=g.slice();h[e]=v;
const r=ls(p,h,b,(e/p.W)|0,e%p.W);
return{grid:h,status:r.status,work:r.work}}
function pr(p,g,b){
let w=0;
let r=ls(p,g,b);w+=r.work;
if(r.status!=="stuck"||w>b)return{status:r.status,work:w};
for(let mo=true;mo;){
mo=false;
for(let e=0;e<g.length;e++){
if(g[e]!==0)continue;
const a=tr(p,g,e,1,b-w);w+=a.work;
if(a.status==="solved"){g.set(a.grid);return{status:"solved",work:w}}
const q=tr(p,g,e,2,b-w);w+=q.work;
if(w>b)return{status:"stuck",work:w};
if(q.status==="solved"){g.set(q.grid);return{status:"solved",work:w}}
if(a.status==="contra"&&q.status==="contra")return{status:"contra",work:w};
let ch=false;
if(a.status==="contra"){g.set(q.grid);ch=true}
else if(q.status==="contra"){g.set(a.grid);ch=true}
else{
for(let i=0;i<g.length;i++)if(g[i]===0&&a.grid[i]!==0&&a.grid[i]===q.grid[i]){g[i]=a.grid[i];ch=true}
if(ch){r=ls(p,g,b-w);w+=r.work;if(r.status!=="stuck")return{status:r.status,work:w}}}
if(ch)mo=true}}
return{status:"stuck",work:w}}
function bc(p,g){
const{W,H}=p;
let be=-1,bn=Infinity;
for(let y=0;y<H;y++){
let n=0,fi=-1;
for(let x=0;x<W;x++)if(g[y*W+x]===0){n++;if(fi<0)fi=y*W+x}
if(n>0&&n<bn){bn=n;be=fi}}
for(let x=0;x<W;x++){
let n=0,fi=-1;
for(let y=0;y<H;y++)if(g[y*W+x]===0){n++;if(fi<0)fi=y*W+x}
if(n>0&&n<bn){bn=n;be=fi}}
return be}
function sr(p,b){
const{W,H}=p;
let w=0;
const g0=new Int8Array(W*H);
const q=pr(p,g0,Math.min(b,100000));w+=q.work;
if(q.status==="solved")return g0;
if(q.status==="contra"||w>b)return null;
const st=[{g:g0,c:-1,s:0,dr:-1,dc:-1}];
while(st.length>0){
const f=st[st.length-1];
if(f.s===0){
const r=ls(p,f.g,b-w,f.dr,f.dc);w+=r.work;
if(w>b)return null;
if(r.status==="contra"){st.pop();continue}
if(r.status==="solved")return f.g;
f.c=bc(p,f.g);f.s=1}
else if(f.s===1){
f.s=2;
const g=f.g.slice();g[f.c]=1;
st.push({g,c:-1,s:0,dr:(f.c/W)|0,dc:f.c%W})}
else if(f.s===2){
f.s=3;
const g=f.g.slice();g[f.c]=2;
st.push({g,c:-1,s:0,dr:(f.c/W)|0,dc:f.c%W})}
else st.pop()}
return null}
for(const id of readdirSync(I).sort()){
const t=readFileSync(I+"/"+id+"/puzzle.txt","utf8").trim().split("\n");
const[W,H]=t[0].split(" ").map(Number);
const cl=l=>l.trim()==="0"?[]:l.trim().split(/\s+/).map(Number);
const rows=t.slice(1,1+H).map(cl);
const cols=t.slice(1+H,1+H+W).map(cl);
const pu={W,H,rows,cols};
const so=sr(pu,Math.max(W,H)>55?60000:150000);
const g=so??new Int8Array(W*H);
const o=[];
for(let y=0;y<H;y++){
let r="";
for(let x=0;x<W;x++)r+=g[y*W+x]===1?"#":".";
o.push(r)}
mkdirSync(O+"/"+id,{recursive:true});
writeFileSync(O+"/"+id+"/solution.txt",o.join("\n")+"\n")}
