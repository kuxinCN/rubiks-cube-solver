// Rubik's Cube solver: two-phase search over three subgroup axes and the inverse cube,
// with a deterministic node budget (no clock). Answers every instance in /input.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// Two-phase Rubik's cube solver prototype.
const FACES = ['U','R','F','D','L','B'];
const MOVE_NAMES = [];
for (const f of FACES) MOVE_NAMES.push(f, f+'2', f+"'");

// ---------- facelet geometry ----------
function faceletGeometry() {
  const list = [];
  const add = (normal, coordFn) => {
    for (let r=0;r<3;r++) for (let c=0;c<3;c++) list.push({normal, coord: coordFn(r,c)});
  };
  add([0,1,0], (r,c)=>[c-1,1,r-1]);          // U
  add([1,0,0], (r,c)=>[1,1-r,1-c]);          // R
  add([0,0,1], (r,c)=>[c-1,1-r,1]);          // F
  add([0,-1,0], (r,c)=>[c-1,-1,1-r]);        // D
  add([-1,0,0], (r,c)=>[-1,1-r,c-1]);        // L
  add([0,0,-1], (r,c)=>[1-c,1-r,-1]);        // B
  return list;
}
const FACELETS = faceletGeometry();
const faceletIndex = new Map(FACELETS.map((f,i)=>[f.coord.join(',')+'|'+f.normal.join(','), i]));

function rotVec(v, axis, dir) { // dir +1 = +90deg right-hand rule, -1 = -90
  const [x,y,z]=v;
  if (axis===0) return dir>0 ? [x,-z,y] : [x,z,-y];
  if (axis===1) return dir>0 ? [z,y,-x] : [-z,y,x];
  return dir>0 ? [-y,x,z] : [y,-x,z];
}
// face: axis, layer value, outward sign. Clockwise viewed from outside = -90deg around outward normal.
const FACE_DEF = [
  {axis:1, layer:1, sign:1},   // U
  {axis:0, layer:1, sign:1},   // R
  {axis:2, layer:1, sign:1},   // F
  {axis:1, layer:-1, sign:-1}, // D
  {axis:0, layer:-1, sign:-1}, // L
  {axis:2, layer:-1, sign:-1}, // B
];
function faceletPerm(move) {
  const face = Math.floor(move/3), power = move%3+1;
  const {axis, layer, sign} = FACE_DEF[face];
  const perm = new Array(54);
  for (let i=0;i<54;i++) {
    let {coord, normal} = FACELETS[i];
    if (coord[axis]===layer) {
      for (let k=0;k<power;k++) {
        coord = rotVec(coord, axis, -sign);
        normal = rotVec(normal, axis, -sign);
      }
    }
    const dest = faceletIndex.get(coord.join(',')+'|'+normal.join(','));
    perm[dest]=i;
  }
  return perm;
}
const FACELET_PERMS = Array.from({length:18},(_,m)=>faceletPerm(m));
function applyMovesToFacelets(s, moves) {
  let a = s.split('');
  for (const m of moves) {
    const p = FACELET_PERMS[m];
    a = p.map(src=>a[src]);
  }
  return a.join('');
}

// ---------- cubie parsing ----------
const CORNER_FACELETS = [[8,9,20],[6,18,38],[0,36,47],[2,45,11],[29,26,15],[27,44,24],[33,53,42],[35,17,51]];
const EDGE_FACELETS = [[5,10],[7,19],[3,37],[1,46],[32,16],[28,25],[30,43],[34,52],[23,12],[21,41],[50,39],[48,14]];
const CORNER_COLORS = [['U','R','F'],['U','F','L'],['U','L','B'],['U','B','R'],['D','F','R'],['D','L','F'],['D','B','L'],['D','R','B']];
const EDGE_COLORS = [['U','R'],['U','F'],['U','L'],['U','B'],['D','R'],['D','F'],['D','L'],['D','B'],['F','R'],['F','L'],['B','L'],['B','R']];
const cornerId = new Map(CORNER_COLORS.map((c,i)=>[[...c].sort().join(''),i]));
const edgeId = new Map(EDGE_COLORS.map((c,i)=>[[...c].sort().join(''),i]));

function parseCube(s) {
  const cp=[],co=[],ep=[],eo=[];
  for (const fl of CORNER_FACELETS) {
    const colors = fl.map(i=>s[i]);
    cp.push(cornerId.get([...colors].sort().join('')));
    co.push(colors.findIndex(c=>c==='U'||c==='D'));
  }
  for (const fl of EDGE_FACELETS) {
    const colors = fl.map(i=>s[i]);
    const id = edgeId.get([...colors].sort().join(''));
    ep.push(id);
    const primary = EDGE_COLORS[id].find(c=>c==='U'||c==='D') ?? EDGE_COLORS[id].find(c=>c==='F'||c==='B');
    eo.push(colors[0]===primary?0:1);
  }
  return {cp,co,ep,eo};
}
const SOLVED_FACELETS = FACES.map(f=>f.repeat(9)).join('');
const MOVE_CUBIES = FACELET_PERMS.map((p,m)=>parseCube(applyMovesToFacelets(SOLVED_FACELETS,[m])));

function applyMoveCubie(st, m) {
  const mc = MOVE_CUBIES[m];
  const cp=new Array(8),co=new Array(8),ep=new Array(12),eo=new Array(12);
  for (let i=0;i<8;i++){ cp[i]=st.cp[mc.cp[i]]; co[i]=(st.co[mc.cp[i]]+mc.co[i])%3; }
  for (let i=0;i<12;i++){ ep[i]=st.ep[mc.ep[i]]; eo[i]=(st.eo[mc.ep[i]]+mc.eo[i])&1; }
  return {cp,co,ep,eo};
}
function applyMovesCubie(st, moves){ for(const m of moves) st=applyMoveCubie(st,m); return st; }

// ---------- coordinates ----------
const Cnk = Array.from({length:13},()=>new Array(13).fill(0));
for(let n=0;n<13;n++){ Cnk[n][0]=Cnk[n][n]=1; for(let k=1;k<n;k++) Cnk[n][k]=Cnk[n-1][k-1]+Cnk[n-1][k]; }
function twistCoord(co){ let v=0; for(let i=0;i<7;i++) v=v*3+co[i]; return v; }
function flipCoord(eo){ let v=0; for(let i=0;i<11;i++) v=v*2+eo[i]; return v; }
function sliceCoord(ep){
  let v=0,b=0;
  for(let i=0;i<12;i++) if(ep[i]>=8){ v+=Cnk[i][b+1]; b++; }
  return v;
}
const FACT=[1,1,2,6,24,120,720,5040,40320];
function permRank(p){
  let v=0;
  for(let i=0;i<p.length;i++){ let c=0; for(let j=i+1;j<p.length;j++) if(p[j]<p[i]) c++; v+=c*FACT[p.length-1-i]; }
  return v;
}
function permUnrank(v,n){
  const avail=Array.from({length:n},(_,i)=>i), p=[];
  for(let i=n-1;i>=0;i--){ const f=FACT[i], idx=Math.floor(v/f); v%=f; p.push(avail.splice(idx,1)[0]); }
  return p;
}
const SOLVED_SLICE = 494;

// ---------- move tables ----------
function buildTables(){
  const twistMove=new Int16Array(2187*18), flipMove=new Int16Array(2048*18), sliceMove=new Int16Array(495*18);
  const cornerMove=new Int32Array(40320*18), udEdgeMove=new Int32Array(40320*18), slicePermMove=new Int16Array(24*18);
  const ident=()=>({cp:[0,1,2,3,4,5,6,7],co:[0,0,0,0,0,0,0,0],ep:[0,1,2,3,4,5,6,7,8,9,10,11],eo:new Array(12).fill(0)});
  for(let t=0;t<2187;t++){
    const st=ident(); let v=t; const co=new Array(8).fill(0); let sum=0;
    for(let i=6;i>=0;i--){ co[i]=v%3; sum+=co[i]; v=Math.floor(v/3); }
    co[7]=(3-(sum%3))%3; st.co=co;
    for(let m=0;m<18;m++) twistMove[t*18+m]=twistCoord(applyMoveCubie(st,m).co);
  }
  for(let f=0;f<2048;f++){
    const st=ident(); const eo=new Array(12).fill(0); let sum=0;
    for(let i=10;i>=0;i--){ eo[i]=(f>>(10-i))&1; sum+=eo[i]; }
    eo[11]=sum&1; st.eo=eo;
    for(let m=0;m<18;m++) flipMove[f*18+m]=flipCoord(applyMoveCubie(st,m).eo);
  }
  for(let s=0;s<495;s++){
    // unrank slice positions
    const pos=[]; let v=s;
    for(let i=11,k=4;k>0;i--){ if(Cnk[i][k]<=v){ v-=Cnk[i][k]; pos.unshift(i); k--; } }
    const st=ident(); const ep=new Array(12); let si=8, ui=0;
    for(let i=0;i<12;i++) ep[i]=pos.includes(i)?si++:ui++;
    st.ep=ep;
    for(let m=0;m<18;m++) sliceMove[s*18+m]=sliceCoord(applyMoveCubie(st,m).ep);
  }
  for(let c=0;c<40320;c++){
    const cp=permUnrank(c,8);
    for(let m=0;m<18;m++){
      const mc=MOVE_CUBIES[m]; const ncp=new Array(8);
      for(let i=0;i<8;i++) ncp[i]=cp[mc.cp[i]];
      cornerMove[c*18+m]=permRank(ncp);
    }
  }
  for(let c=0;c<40320;c++){
    const p=permUnrank(c,8); const ep=[...p,8,9,10,11];
    for(let m=0;m<18;m++){
      const mc=MOVE_CUBIES[m]; const nep=new Array(12);
      for(let i=0;i<12;i++) nep[i]=ep[mc.ep[i]];
      udEdgeMove[c*18+m]=permRank(nep.slice(0,8));
    }
  }
  for(let c=0;c<24;c++){
    const p=permUnrank(c,4).map(x=>x+8); const ep=[0,1,2,3,4,5,6,7,...p];
    for(let m=0;m<18;m++){
      const mc=MOVE_CUBIES[m]; const nep=new Array(12);
      for(let i=0;i<12;i++) nep[i]=ep[mc.ep[i]];
      slicePermMove[c*18+m]=permRank(nep.slice(8).map(x=>x-8));
    }
  }
  return {twistMove,flipMove,sliceMove,cornerMove,udEdgeMove,slicePermMove};
}

// ---------- pruning tables (BFS) ----------
function bfsPrune(sizeA, sizeB, moveA, moveB, startA, startB, moves){
  const table=new Int8Array(sizeA*sizeB).fill(-1);
  const queue=new Int32Array(sizeA*sizeB);
  let qh=0,qt=0;
  const start=startA*sizeB+startB;
  table[start]=0; queue[qt++]=start;
  while(qh<qt){
    const cur=queue[qh++]; const a=Math.floor(cur/sizeB), b=cur%sizeB; const d=table[cur]+1;
    for(const m of moves){
      const na=moveA[a*18+m], nb=moveB[b*18+m];
      const idx=na*sizeB+nb;
      if(table[idx]<0){ table[idx]=d; queue[qt++]=idx; }
    }
  }
  return table;
}

const PHASE2_MOVES=[0,1,2,9,10,11,4,13,7,16]; // U,U2,U',D,D2,D',R2,L2,F2,B2
const ALL_MOVES=Array.from({length:18},(_,i)=>i);

class Solver {
  constructor(){
    this.T=buildTables();
    const {twistMove,flipMove,sliceMove,cornerMove,udEdgeMove,slicePermMove}=this.T;
    this.pruneTwistSlice=bfsPrune(2187,495,twistMove,sliceMove,0,SOLVED_SLICE,ALL_MOVES);
    this.pruneFlipSlice=bfsPrune(2048,495,flipMove,sliceMove,0,SOLVED_SLICE,ALL_MOVES);
    this.pruneCornerSlice=bfsPrune(40320,24,cornerMove,slicePermMove,0,0,PHASE2_MOVES);
    this.pruneEdgeSlice=bfsPrune(40320,24,udEdgeMove,slicePermMove,0,0,PHASE2_MOVES);
  }
  h1(twist,flip,slice){
    const a=this.pruneTwistSlice[twist*495+slice];
    const b=this.pruneFlipSlice[flip*495+slice];
    return a>b?a:b;
  }
  h2(cp,ud,sp){
    const a=this.pruneCornerSlice[cp*24+sp];
    const b=this.pruneEdgeSlice[ud*24+sp];
    return a>b?a:b;
  }
  // phase2 IDA: returns path array or null; budget object {nodes, limit}
  phase2(cp,ud,sp,maxDepth,budget){
    const {cornerMove,udEdgeMove,slicePermMove}=this.T;
    const pcs=this.pruneCornerSlice, pes=this.pruneEdgeSlice;
    const path=new Int8Array(24); let resultDepth=0;
    const dfs=(cp,ud,sp,depth,bound,prevFace)=>{
      if(++budget.nodes>budget.limit) return false;
      const a=pcs[cp*24+sp], b=pes[ud*24+sp];
      const h=a>b?a:b;
      if(h===0){ resultDepth=depth; return true; }
      if(depth+h>bound) return false;
      for(let i=0;i<10;i++){
        const m=PHASE2_MOVES[i];
        const face=(m/3)|0;
        if(face===prevFace) continue;
        if(prevFace>=0 && (face%3)===(prevFace%3) && face<prevFace) continue;
        path[depth]=m;
        if(dfs(cornerMove[cp*18+m],udEdgeMove[ud*18+m],slicePermMove[sp*18+m],depth+1,bound,face)) return true;
        if(budget.nodes>budget.limit) return false;
      }
      return false;
    };
    const a0=pcs[cp*24+sp], b0=pes[ud*24+sp];
    const startH=a0>b0?a0:b0;
    for(let bound=startH;bound<=maxDepth;bound++){
      if(dfs(cp,ud,sp,0,bound,-1)) return Array.from(path.slice(0,resultDepth));
      if(budget.nodes>budget.limit) return null;
    }
    return null;
  }
  phase2Coords(st){
    return [permRank(st.cp), permRank(st.ep.slice(0,8)), permRank(st.ep.slice(8).map(x=>x-8))];
  }
  phase2CoordsFromPath(st,path,depth){
    let cp=st.cp.slice(), ep=st.ep.slice();
    let ncp=new Array(8), nep=new Array(12);
    for(let k=0;k<depth;k++){
      const mc=MOVE_CUBIES[path[k]];
      for(let i=0;i<8;i++) ncp[i]=cp[mc.cp[i]];
      for(let i=0;i<12;i++) nep[i]=ep[mc.ep[i]];
      const tcp=cp; cp=ncp; ncp=tcp;
      const tep=ep; ep=nep; nep=tep;
    }
    return [permRank(cp), permRank(ep.slice(0,8)), permRank(ep.slice(8).map(x=>x-8))];
  }
  // Phase2 greedy DFS: first solution within maxDepth, children ordered by heuristic.
  phase2Greedy(cp,ud,sp,maxDepth,budget){
    const {cornerMove,udEdgeMove,slicePermMove}=this.T;
    const path=[];
    const dfs=(cp,ud,sp,depth,prevFace)=>{
      if(budget.nodes++>budget.limit) return false;
      const h=this.h2(cp,ud,sp);
      if(h===0) return true;
      if(depth+h>maxDepth) return false;
      const children=[];
      for(const m of PHASE2_MOVES){
        const face=Math.floor(m/3);
        if(face===prevFace) continue;
        if(prevFace>=0 && (face%3)===(prevFace%3) && face<prevFace) continue;
        const ncp=cornerMove[cp*18+m], nud=udEdgeMove[ud*18+m], nsp=slicePermMove[sp*18+m];
        const ch=this.h2(ncp,nud,nsp);
        if(depth+1+ch>maxDepth) continue;
        children.push([ch,m,ncp,nud,nsp]);
      }
      children.sort((a,b)=>a[0]-b[0]);
      for(const [,m,ncp,nud,nsp] of children){
        path.push(m);
        if(dfs(ncp,nud,nsp,depth+1,Math.floor(m/3))) return true;
        path.pop();
        if(budget.nodes>budget.limit) return false;
      }
      return false;
    };
    return dfs(cp,ud,sp,0,-1) ? [...path] : null;
  }
  // Collect phase1 paths reaching G1 with depth <= maxDepth.
  collectPhase1(twist0,flip0,slice0,maxDepth,maxLeaves,budget){
    const {twistMove,flipMove,sliceMove}=this.T;
    const leaves=[]; const path=[];
    const dfs=(twist,flip,slice,depth,prevFace)=>{
      if(leaves.length>=maxLeaves || budget.nodes>budget.limit) return;
      budget.nodes++;
      const h=this.h1(twist,flip,slice);
      if(depth+h>maxDepth) return;
      if(h===0){ leaves.push([...path]); return; }
      if(depth>=maxDepth) return;
      const children=[];
      for(let m=0;m<18;m++){
        const face=Math.floor(m/3);
        if(face===prevFace) continue;
        if(prevFace>=0 && (face%3)===(prevFace%3) && face<prevFace) continue;
        const nt=twistMove[twist*18+m], nf=flipMove[flip*18+m], ns=sliceMove[slice*18+m];
        const ch=this.h1(nt,nf,ns);
        if(depth+1+ch>maxDepth) continue;
        children.push([ch,m,nt,nf,ns]);
      }
      children.sort((a,b)=>a[0]-b[0]);
      for(const [,m,nt,nf,ns] of children){
        path.push(m);
        dfs(nt,nf,ns,depth+1,Math.floor(m/3));
        path.pop();
        if(leaves.length>=maxLeaves || budget.nodes>budget.limit) return;
      }
    };
    dfs(twist0,flip0,slice0,0,-1);
    return leaves;
  }
  // Integrated search for a solution with total length <= T, phase1 depth <= maxPhase1.
  searchBound(st,twist0,flip0,slice0,T,maxPhase1,budget,phase2Cap=100000){
    const {twistMove,flipMove,sliceMove}=this.T;
    const pts=this.pruneTwistSlice, pfs=this.pruneFlipSlice;
    const path=new Int8Array(24);
    let result=null;
    // per-depth child buffers
    const cMove=[],cH=[],cTw=[],cFl=[],cSl=[];
    for(let d=0;d<24;d++){ cMove.push(new Int8Array(18)); cH.push(new Int8Array(18)); cTw.push(new Int16Array(18)); cFl.push(new Int16Array(18)); cSl.push(new Int16Array(18)); }
    const dfs=(twist,flip,slice,depth,prevFace)=>{
      if(result || budget.nodes>budget.limit) return true;
      budget.nodes++;
      const a=pts[twist*495+slice], b=pfs[flip*495+slice];
      const h=a>b?a:b;
      if(depth+h>maxPhase1 || depth+h>T) return false;
      if(h===0){
        const [cp,ud,sp]=this.phase2CoordsFromPath(st,path,depth);
        if(depth+this.h2(cp,ud,sp)<=T){
          const sub={nodes:0,limit:phase2Cap};
          const p2=this.phase2(cp,ud,sp,T-depth,sub);
          budget.nodes+=sub.nodes;
          if(p2){ result=[...Array.from(path.slice(0,depth)),...p2]; return true; }
        }
        if(depth>=maxPhase1) return false;
      } else if(depth>=maxPhase1) return false;
      const cm=cMove[depth],ch=cH[depth],ct=cTw[depth],cf=cFl[depth],cs=cSl[depth];
      let n=0;
      for(let m=0;m<18;m++){
        const face=(m/3)|0;
        if(face===prevFace) continue;
        if(prevFace>=0 && (face%3)===(prevFace%3) && face<prevFace) continue;
        const nt=twistMove[twist*18+m], nf=flipMove[flip*18+m], ns=sliceMove[slice*18+m];
        const aa=pts[nt*495+ns], bb=pfs[nf*495+ns];
        const hh=aa>bb?aa:bb;
        if(depth+1+hh>maxPhase1) continue;
        // insertion sort by hh
        let i=n++;
        while(i>0 && ch[i-1]>hh){ cm[i]=cm[i-1]; ch[i]=ch[i-1]; ct[i]=ct[i-1]; cf[i]=cf[i-1]; cs[i]=cs[i-1]; i--; }
        cm[i]=m; ch[i]=hh; ct[i]=nt; cf[i]=nf; cs[i]=ns;
      }
      for(let i=0;i<n;i++){
        path[depth]=cm[i];
        if(dfs(ct[i],cf[i],cs[i],depth+1,(cm[i]/3)|0)) return true;
        if(budget.nodes>budget.limit) return true;
      }
      return false;
    };
    dfs(twist0,flip0,slice0,0,-1);
    return result;
  }
  solve(facelets, nodeLimit=3000000, opts={}){
    const st=parseCube(facelets);
    const twist0=twistCoord(st.co), flip0=flipCoord(st.eo), slice0=sliceCoord(st.ep);
    const budget={nodes:0,limit:nodeLimit};
    let best=null; const bestLimit=opts.bestLength ?? Infinity;
    const depths=opts.depths ?? [8,9,10,11,12];
    const leafLimit=opts.leafLimit ?? 4000;
    const tryLimit=opts.tryLimit ?? 300;
    // Collect G1 leaves at increasing phase1 depth limits, evaluate promising ones.
    for(const maxDepth of depths){
      const leaves=this.collectPhase1(twist0,flip0,slice0,maxDepth,leafLimit,budget);
      const scored=[];
      for(const p1 of leaves){
        if(p1.length>=Math.min(best?.length ?? Infinity,bestLimit)) continue;
        const st2=applyMovesCubie(st,p1);
        const [cp,ud,sp]=this.phase2Coords(st2);
        const h2=this.h2(cp,ud,sp);
        if(p1.length+h2>=Math.min(best?.length ?? Infinity,bestLimit)) continue;
        scored.push([p1.length+h2,p1,cp,ud,sp]);
      }
      scored.sort((a,b)=>a[0]-b[0]);
      for(const [,p1,cp,ud,sp] of scored.slice(0,tryLimit)){
        const bound=(Math.min(best?.length ?? Infinity,bestLimit,23)-1)-p1.length;
        if(bound<0) continue;
        const sub={nodes:0,limit:200000};
        const p2=this.phase2Greedy(cp,ud,sp,bound,sub);
        budget.nodes+=sub.nodes;
        if(p2){
          const total=[...p1,...p2];
          if(!best || total.length<best.length) best=total;
          if(best.length<=15) return {moves:best,nodes:budget.nodes};
        }
        if(budget.nodes>budget.limit) return {moves:best,nodes:budget.nodes};
      }
      if(best && best.length<=16) break;
      if(budget.nodes>budget.limit) break;
    }
    return {moves:best, nodes:budget.nodes};
  }
  searchTotal(st,twist0,flip0,slice0,T,budget){
    const {twistMove,flipMove,sliceMove}=this.T;
    const path=[];
    let result=null;
    const maxPhase1=Math.min(12,T);
    const dfs=(twist,flip,slice,depth,prevFace)=>{
      if(result) return true;
      if(budget.nodes++>budget.limit) return true; // abort
      const h=this.h1(twist,flip,slice);
      if(depth+h>T) return false;
      if(h===0){
        // in G1
        const st2=applyMovesCubie(st,path);
        const [cp,ud,sp]=this.phase2Coords(st2);
        const h2=this.h2(cp,ud,sp);
        if(depth+h2<=T){
          const p2=this.phase2(cp,ud,sp,T-depth,budget);
          if(p2){ result=[...path,...p2]; return true; }
        }
        // continue searching deeper phase1 for a better total
        if(depth>=maxPhase1) return false;
      } else if(depth>=maxPhase1) return false;
      // generate children ordered by heuristic
      const children=[];
      for(let m=0;m<18;m++){
        const face=Math.floor(m/3);
        if(face===prevFace) continue;
        if(prevFace>=0 && (face%3)===(prevFace%3) && face<prevFace) continue;
        const nt=twistMove[twist*18+m], nf=flipMove[flip*18+m], ns=sliceMove[slice*18+m];
        const ch=this.h1(nt,nf,ns);
        if(depth+1+ch>T) continue;
        children.push([ch,m,nt,nf,ns]);
      }
      children.sort((a,b)=>a[0]-b[0]);
      for(const [,m,nt,nf,ns] of children){
        path.push(m);
        if(dfs(nt,nf,ns,depth+1,Math.floor(m/3))) return true;
        path.pop();
        if(budget.nodes>budget.limit) return true;
      }
      return false;
    };
    dfs(twist0,flip0,slice0,0,-1);
    return result;
  }
}
function cubieToFacelets(st){
  const out=new Array(54);
  FACES.forEach((f,i)=>{ out[i*9+4]=f; });
  for(let i=0;i<8;i++){
    const colors=CORNER_COLORS[st.cp[i]]; const o=st.co[i];
    CORNER_FACELETS[i].forEach((fl,j)=>{ out[fl]=colors[(j-o+3)%3]; });
  }
  for(let i=0;i<12;i++){
    const colors=EDGE_COLORS[st.ep[i]]; const o=st.eo[i];
    EDGE_FACELETS[i].forEach((fl,j)=>{ out[fl]=colors[(j+o)%2]; });
  }
  return out.join('');
}
function inverseFacelets(s){
  const st=parseCube(s);
  const cp=new Array(8),co=new Array(8),ep=new Array(12),eo=new Array(12);
  for(let i=0;i<8;i++){ cp[st.cp[i]]=i; co[st.cp[i]]=(3-st.co[i])%3; }
  for(let i=0;i<12;i++){ ep[st.ep[i]]=i; eo[st.ep[i]]=st.eo[i]; }
  return cubieToFacelets({cp,co,ep,eo});
}
function invertMoves(moves){
  return [...moves].reverse().map(m=>{
    const face=Math.floor(m/3), power=m%3; // 0=quarter,1=half,2=ccw
    return face*3+(power===1?1:(2-power));
  });
}
// ---------- whole-cube rotations ----------
// Rotation matrix rows: newCoord[i] = sum_j M[i][j]*coord[j], entries in {-1,0,1}, det=+1.
function allRotations(){
  const rots=[];
  const axes=[[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]];
  for(const ux of axes) for(const uy of axes){
    if(ux.some((v,i)=>v&&uy[i])) continue;
    const uz=[ux[1]*uy[2]-ux[2]*uy[1], ux[2]*uy[0]-ux[0]*uy[2], ux[0]*uy[1]-ux[1]*uy[0]];
    // rows are images of basis? We need matrix M with M*e_x, M*e_y, M*e_z as columns ux,uy,uz for det +1.
    const M=[[ux[0],uy[0],uz[0]],[ux[1],uy[1],uz[1]],[ux[2],uy[2],uz[2]]];
    rots.push(M);
  }
  return rots;
}
function applyMat(M,v){ return [0,1,2].map(i=>M[i][0]*v[0]+M[i][1]*v[1]+M[i][2]*v[2]); }
// Colors are relabeled so centers match face names after rotation: a sticker whose
// original color is face f (normal dir d_f) gets new color = face whose dir is M*d_f.
const FACE_DIRS=[[0,1,0],[1,0,0],[0,0,1],[0,-1,0],[-1,0,0],[0,0,-1]];
function rotateFacelets(s,M){
  const out=new Array(54);
  const colorMap={};
  FACES.forEach((f,i)=>{
    const d=applyMat(M,FACE_DIRS[i]);
    const j=FACE_DIRS.findIndex(x=>x.join(',')===d.join(','));
    colorMap[f]=FACES[j];
  });
  for(let i=0;i<54;i++){
    const coord=applyMat(M,FACELETS[i].coord);
    const normal=applyMat(M,FACELETS[i].normal);
    const dest=faceletIndex.get(coord.join(',')+'|'+normal.join(','));
    out[dest]=colorMap[s[i]];
  }
  return out.join('');
}
// A move on the rotated cube (face f') corresponds to original face f with M*dir_f = dir_f'.
function unrotateMove(m,M){
  const face=Math.floor(m/3), power=m%3;
  for(let f=0;f<6;f++){
    const d=applyMat(M,FACE_DIRS[f]);
    if(d.join(',')===FACE_DIRS[face].join(',')) return f*3+power;
  }
  throw new Error('no face');
}
{ MOVE_NAMES };

function coords(st){let twist=0;for(let k=0;k<7;k++)twist=twist*3+st.co[k];let flip=0;for(let k=0;k<11;k++)flip=flip*2+st.eo[k];const C=(n,k)=>{let r=1;for(let j=0;j<k;j++)r=r*(n-j)/(j+1);return r};let slice=0,b=0;for(let k=0;k<12;k++)if(st.ep[k]>=8){slice+=C(k,b+1);b++;}return[twist,flip,slice];}
const rots=allRotations(); const picks=[];
for(const target of [[0,1,0],[1,0,0],[0,0,1]]) picks.push(rots.find(M=>[M[0][1],M[1][1],M[2][1]].join(',')===target.join(',')));
function solveCube(s,cube,improveBudget=3500000){
  const fb=s.solve(cube,2000000,{depths:[9,10,11],leafLimit:4000,tryLimit:120});
  let best=fb.moves; let nodes=fb.nodes;
  const variants=[];
  for(const inv of [false,true]){ const base=inv?inverseFacelets(cube):cube;
    for(const M of picks){ const rc=rotateFacelets(base,M); const st=parseCube(rc); const c=coords(st); variants.push({inv,M,st,c,rc,h:s.h1(...c)}); } }
  variants.sort((a,b)=>a.h-b.h);
  let left=improveBudget;
  const tryT=(T,cap)=>{
    let used=0;
    for(const v of variants){
      if(used>=cap || left<=0) break;
      const budget={nodes:0,limit:Math.min(cap-used,left)};
      const r=s.searchBound(v.st,...v.c,T,12,budget,200000);
      used+=budget.nodes; nodes+=budget.nodes; left-=budget.nodes;
      if(r){ let orig=r.map(m=>unrotateMove(m,v.M)); if(v.inv) orig=invertMoves(orig); best=orig; return true; }
    }
    return false;
  };
  if(best.length>20){
    for(const v of variants){
      const r=s.solve(v.rc,2000000,{depths:[9,10,11],leafLimit:4000,tryLimit:120,bestLength:best.length});
      nodes+=r.nodes; left-=r.nodes;
      if(r.moves){ let orig=r.moves.map(m=>unrotateMove(m,v.M)); if(v.inv) orig=invertMoves(orig); if(orig.length<best.length) best=orig; if(best.length<=20) break; }
    }
  }
  if(best.length>20) tryT(20, 800000);
  if(best.length>19) tryT(19, Math.floor(improveBudget*0.8));
  if(best.length>20) tryT(20, left);
  else if(best.length===20 && left>0) tryT(19, left);
  else if(best.length===19 && left>800000) tryT(18, 800000);
  return {moves:best,nodes};
}

// ---------- entry ----------
const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const solver = new Solver();
for (const id of readdirSync(INPUT_DIR).sort()) {
  const cube = readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim();
  const { moves } = solveCube(solver, cube, 4000000);
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), (moves ? moves.map(m => MOVE_NAMES[m]).join(' ') : '') + '\n');
}
