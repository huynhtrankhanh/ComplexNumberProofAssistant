import * as math from 'mathjs';
import { v4 as uuid } from "uuid";
import { createHash } from "crypto";

const runtimeNonce = uuid() + uuid();
const hash = (x: string) => "aa" + createHash("sha256").update(x + runtimeNonce).digest('hex');

////////////////////////
// AST Types
////////////////////////

export type Sort = 'real' | 'complex';

export type Expr = VarNode | ConstNode | OpNode | FuncNode;
export interface VarNode { type: 'var'; name: string; sort: Sort; }
export interface ConstNode { type: 'const'; value: string | number; sort: Sort; }
export interface OpNode { type: 'op'; op: 'add' | 'sub' | 'mul' | 'div' | 'neg' | 'pow'; args: Expr[]; }
export interface FuncNode { type: 'func'; name: string; args: Expr[]; sort?: Sort; }

export interface FactEq { kind: 'eq'; lhs: Expr; rhs: Expr; }
export interface FactNeq { kind: 'neq'; lhs: Expr; rhs: Expr; }
export interface FactCmp { kind: 'lt' | 'le' | 'gt' | 'ge'; lhs: Expr; rhs: Expr; }
export interface BoundVar { name: string; sort: Sort; }
export interface FactQuantifier { kind: 'forall' | 'exists'; vars: BoundVar[]; body: Fact; }
export type Fact = FactEq | FactNeq | FactCmp | FactQuantifier;

export function isBinaryFact(f: Fact): f is FactEq | FactNeq | FactCmp {
  return f.kind === 'eq' || f.kind === 'neq' || f.kind === 'lt' || f.kind === 'le' || f.kind === 'gt' || f.kind === 'ge';
}

////////////////////////
// Commands
////////////////////////
export type Command = CmdDuoneng | CmdBuli | CmdFanzheng | CmdRewrite | CmdReverse | CmdCertain;
export interface CmdDuoneng { cmd: '多能'; denomProofs?: string[]; }
export interface CmdBuli { cmd: '不利'; newName: string; component: Expr; hypothesis: string; }
export interface CmdFanzheng { cmd: '反证'; hypName: string; }
export interface CmdRewrite { cmd: '再写'; occurrence?: number; equalityName: string; }
export interface CmdReverse { cmd: '重反'; oldName: string; newName: string; }
export interface CmdCertain { cmd: '确定'; }

////////////////////////
// Utilities
////////////////////////

export function deepClone<T>(x: T): T { return JSON.parse(JSON.stringify(x)); }

export function exprEquals(a: Expr, b: Expr): boolean {
  if (a.type !== b.type) return false;
  switch (a.type) {
    case 'var': return (b as VarNode).name === a.name && (b as VarNode).sort === a.sort;
    case 'const': return (b as ConstNode).value === a.value && (b as ConstNode).sort === a.sort;
    case 'op': {
      const B = b as OpNode; if (a.op !== B.op) return false; if (a.args.length !== B.args.length) return false;
      for (let i = 0; i < a.args.length; i++) if (!exprEquals(a.args[i], B.args[i])) return false;
      return true;
    }
    case 'func': {
      const B = b as FuncNode; if (a.name !== B.name) return false; if (a.args.length !== B.args.length) return false;
      for (let i = 0; i < a.args.length; i++) if (!exprEquals(a.args[i], B.args[i])) return false;
      return true;
    }
  }
}

export type Path = (number | 'lhs' | 'rhs')[];

export function factEquals(a: Fact, b: Fact): boolean {
  if (a.kind !== b.kind) return false;
  switch (a.kind) {
    case 'eq':
    case 'neq':
    case 'lt':
    case 'le':
    case 'gt':
    case 'ge': {
      const A = a as FactEq | FactNeq | FactCmp;
      const B = b as FactEq | FactNeq | FactCmp;
      return exprEquals(A.lhs, B.lhs) && exprEquals(A.rhs, B.rhs);
    }
    case 'forall':
    case 'exists': {
      const A = a as FactQuantifier;
      const B = b as FactQuantifier;
      if (A.vars.length !== B.vars.length) return false;
      for (let i = 0; i < A.vars.length; i++) {
        if (A.vars[i].name !== B.vars[i].name || A.vars[i].sort !== B.vars[i].sort) return false;
      }
      return factEquals(A.body, B.body);
    }
  }
  return false;
}

export function findOccurrencesInExpr(root: Expr, target: Expr): Path[] {
  const res: Path[] = [];
  function rec(node: Expr, path: Path) {
    if (exprEquals(node, target)) res.push(path.slice());
    if (node.type === 'op' || node.type === 'func') node.args.forEach((ch, i) => { path.push(i); rec(ch, path); path.pop(); });
  }
  rec(root, []);
  return res;
}

export function getAtPathInFact(f: Fact, path: Path): Expr {
  let node: any = f;
  for (const p of path) {
    if (p === 'lhs') node = node.lhs;
    else if (p === 'rhs') node = node.rhs;
    else node = node.args[p as number];
  }
  return node as Expr;
}

export function setAtPathInFact(f: Fact, path: Path, replacement: Expr): void {
  if (path.length === 0) throw new Error('cannot replace the root fact directly');
  const parentPath = path.slice(0, -1);
  const last = path[path.length - 1];
  let parent: any = f;
  for (const p of parentPath) {
    if (p === 'lhs') parent = parent.lhs;
    else if (p === 'rhs') parent = parent.rhs;
    else parent = parent.args[p as number];
  }
  if (last === 'lhs') parent.lhs = replacement;
  else if (last === 'rhs') parent.rhs = replacement;
  else parent.args[last as number] = replacement;
}

////////////////////////
// Helper function for 不利 command
////////////////////////
function canProveNonZero(expr: Expr, component: Expr): boolean {
  // Check if component appears in expr in a way that it must be non-zero
  // given that expr ≠ 0
  
  if (exprEquals(expr, component)) {
    // The entire expression equals the component, so yes
    return true;
  }
  
  if (expr.type === 'op') {
    if (expr.op === 'mul') {
      // If product ≠ 0, all factors must be ≠ 0
      for (const arg of expr.args) {
        if (canProveNonZero(arg, component)) return true;
      }
    } else if (expr.op === 'div') {
      // If quotient ≠ 0, both numerator and denominator must be ≠ 0
      if (canProveNonZero(expr.args[0], component)) return true;
      if (canProveNonZero(expr.args[1], component)) return true;
    } else if (expr.op === 'neg') {
      // If -x ≠ 0, then x ≠ 0
      return canProveNonZero(expr.args[0], component);
    }
    // For add/sub, we can't deduce individual terms are non-zero
  } else if (expr.type === 'func') {
    // For certain functions, we might be able to deduce non-zero
    // For now, we'll be conservative
    if (expr.name === 'sqnorm' || expr.name === 'Re' || expr.name === 'Im' || expr.name === 'conj') {
      // If sqnorm(x) ≠ 0, then x ≠ 0
      return canProveNonZero(expr.args[0], component);
    }
  }
  
  return false;
}

////////////////////////
// Expr factory
////////////////////////
export const Expr = {
  var: (name: string, sort: Sort = 'complex'): VarNode => ({ type: 'var', name, sort }),
  realVar: (name: string): VarNode => Expr.var(name, 'real'),
  complexVar: (name: string): VarNode => Expr.var(name, 'complex'),
  const: (v: string | number, sort?: Sort): ConstNode => ({ type: 'const', value: v, sort: sort || (typeof v === 'number' ? 'real' : 'complex') }),
  realConst: (v: number): ConstNode => Expr.const(v, 'real'),
  complexConst: (v: string | number): ConstNode => Expr.const(v, 'complex'),
  add: (...args: Expr[]) => ({ type: 'op', op: 'add', args } as OpNode),
  sub: (a: Expr, b: Expr) => ({ type: 'op', op: 'sub', args: [a, b] } as OpNode),
  mul: (...args: Expr[]) => ({ type: 'op', op: 'mul', args } as OpNode),
  div: (a: Expr, b: Expr) => ({ type: 'op', op: 'div', args: [a, b] } as OpNode),
  neg: (a: Expr) => ({ type: 'op', op: 'neg', args: [a] } as OpNode),
  pow: (a: Expr, b: Expr) => ({ type: 'op', op: 'pow', args: [a, b] } as OpNode),
  func: (name: string, args: Expr[], sort?: Sort) => ({ type: 'func', name, args, sort } as FuncNode),
  conj: (x: Expr) => Expr.func('conj', [x], 'complex'),
  Re: (x: Expr) => Expr.func('Re', [x], 'real'),
  Im: (x: Expr) => Expr.func('Im', [x], 'real'),
  sqnorm: (x: Expr) => Expr.func('sqnorm', [x], 'real'),
  toComplex: (x: Expr) => Expr.func('real_to_complex', [x], 'complex'),
  eq: (a: Expr, b: Expr): FactEq => ({ kind: 'eq', lhs: a, rhs: b }),
  neq: (a: Expr, b: Expr): FactNeq => ({ kind: 'neq', lhs: a, rhs: b }),
  lt: (a: Expr, b: Expr): FactCmp => ({ kind: 'lt', lhs: a, rhs: b }),
  le: (a: Expr, b: Expr): FactCmp => ({ kind: 'le', lhs: a, rhs: b }),
  gt: (a: Expr, b: Expr): FactCmp => ({ kind: 'gt', lhs: a, rhs: b }),
  ge: (a: Expr, b: Expr): FactCmp => ({ kind: 'ge', lhs: a, rhs: b }),
  forall: (vars: BoundVar | BoundVar[], body: Fact): FactQuantifier => ({ kind: 'forall', vars: Array.isArray(vars) ? vars.map(v => ({ ...v })) : [{ ...(vars as BoundVar) }], body: deepClone(body) }),
  exists: (vars: BoundVar | BoundVar[], body: Fact): FactQuantifier => ({ kind: 'exists', vars: Array.isArray(vars) ? vars.map(v => ({ ...v })) : [{ ...(vars as BoundVar) }], body: deepClone(body) }),
};

////////////////////////
// mathjs conversion: two variants
////////////////////////
const OPAQUE_FUNC_MAP: Record<string, string> = { conj: 'F_CONJ', Re: 'F_RE', Im: 'F_IM', sqnorm: 'F_SQNORM', real_to_complex: 'F_REAL_TO_COMPLEX' };
export function exprToMathJSStringOpaque(expr: Expr): string {
  switch (expr.type) {
    case 'var': return expr.name;
    case 'const': return (typeof expr.value === 'number') ? String(expr.value) : String(expr.value);
    case 'op': {
      if (expr.op === 'add') return "(" + expr.args.map(exprToMathJSStringOpaque).join(' + ') + ")";
      if (expr.op === 'sub') return `(${exprToMathJSStringOpaque(expr.args[0])} - ${exprToMathJSStringOpaque(expr.args[1])})`;
      if (expr.op === 'mul') return "(" + expr.args.map(a => `(${exprToMathJSStringOpaque(a)})`).join(' * ') + ")";
      if (expr.op === 'div') return `(${exprToMathJSStringOpaque(expr.args[0])} / ${exprToMathJSStringOpaque(expr.args[1])})`;
      if (expr.op === 'neg') return `(-${exprToMathJSStringOpaque(expr.args[0])})`;
      if (expr.op === 'pow') return `(${exprToMathJSStringOpaque(expr.args[0])} ^ ${exprToMathJSStringOpaque(expr.args[1])})`;
      return ((x: never): string => x)(expr.op);
    }
    case 'func': {
      // if subtree is constant we use the real function
      if (isConstantExpr(expr)) return exprToMathJSStringReal(expr);
      const fname = OPAQUE_FUNC_MAP[expr.name] || expr.name;
      return hash(`${fname}(${expr.args.map(exprToMathJSStringOpaque).join(',')})`);
    }
  }
}

export function exprToMathJSStringReal(expr: Expr): string {
  switch (expr.type) {
    case 'var': return expr.name;
    case 'const': return (typeof expr.value === 'number') ? String(expr.value) : String(expr.value);
    case 'op': {
      if (expr.op === 'add') return "(" + expr.args.map(exprToMathJSStringReal).join(' + ') + ")";
      if (expr.op === 'sub') return `(${exprToMathJSStringReal(expr.args[0])} - ${exprToMathJSStringReal(expr.args[1])})`;
      if (expr.op === 'mul') return "(" + expr.args.map(a => `(${exprToMathJSStringReal(a)})`).join(' * ') + ")";
      if (expr.op === 'div') return `(${exprToMathJSStringReal(expr.args[0])} / ${exprToMathJSStringReal(expr.args[1])})`;
      if (expr.op === 'neg') return `(-${exprToMathJSStringReal(expr.args[0])})`;
      if (expr.op === 'pow') return `(${exprToMathJSStringReal(expr.args[0])} ^ ${exprToMathJSStringReal(expr.args[1])})`;
      return ((x: never): string => x)(expr.op);
    }
    case 'func': {
      const argStrs = expr.args.map(exprToMathJSStringReal);
      if (expr.name === 'conj') return `conj(${argStrs.join(',')})`;
      if (expr.name === 'Re') return `re(${argStrs.join(',')})`;
      if (expr.name === 'Im') return `im(${argStrs.join(',')})`;
      if (expr.name === 'sqnorm') {
        const a = argStrs[0];
        return `(${a} * conj(${a}))`;
      }
      if (expr.name === 'real_to_complex') {
        const a = argStrs[0];
        return `complex(${a}, 0)`;
      }
      return `${expr.name}(${argStrs.join(',')})`;
    }
  }
}

export function isConstantExpr(e: Expr): boolean {
  if (e.type === 'const') return true;
  if (e.type === 'var') return false;
  if (e.type === 'op' || e.type === 'func') return e.args.every(isConstantExpr);
  return false;
}

export function collectDenominatorsInExpr(expr: Expr): Expr[] {
  const dens: Expr[] = [];
  function rec(node: Expr) {
    if (node.type === 'op') {
      if (node.op === 'div') { dens.push(node.args[1]); rec(node.args[0]); rec(node.args[1]); }
      else node.args.forEach(rec);
    } else if (node.type === 'func') node.args.forEach(rec);
  }
  rec(expr); return dens;
}

////////////////////////
// Pattern matching utilities for rewrite rules
////////////////////////

function isPatternVar(v: VarNode): boolean { return v.name.length > 0 && (v.name[0] === '?' || v.name[0] === '$'); }

type Bindings = Record<string, Expr>;

function patternMatch(pattern: Expr, node: Expr, bindings: Bindings): boolean {
  if (pattern.type === 'var' && isPatternVar(pattern)) {
    const key = pattern.name;
    if (bindings[key]) return exprEquals(bindings[key], node);
    bindings[key] = deepClone(node);
    return true;
  }
  if (pattern.type !== node.type) return false;
  if (pattern.type === 'const') {
    const p = pattern as ConstNode; const n = node as ConstNode;
    return n.value === p.value && n.sort === p.sort;
  }
  if (pattern.type === 'var') {
    const p = pattern as VarNode; const n = node as VarNode;
    return p.name === n.name && p.sort === n.sort;
  }
  if (pattern.type === 'op') {
    const p = pattern as OpNode; const n = node as OpNode;
    if (p.op !== n.op) return false; if (p.args.length !== n.args.length) return false;
    for (let i = 0; i < p.args.length; i++) if (!patternMatch(p.args[i], n.args[i], bindings)) return false;
    return true;
  }
  if (pattern.type === 'func') {
    const p = pattern as FuncNode; const n = node as FuncNode;
    if (p.name !== n.name) return false; if (p.args.length !== n.args.length) return false;
    for (let i = 0; i < p.args.length; i++) if (!patternMatch(p.args[i], n.args[i], bindings)) return false;
    return true;
  }
  return false;
}

function instantiate(pattern: Expr, bindings: Bindings): Expr {
  if (pattern.type === 'var' && isPatternVar(pattern)) {
    const b = bindings[pattern.name];
    if (!b) throw new Error(`unbound pattern variable ${pattern.name}`);
    return deepClone(b);
  }
  if (pattern.type === 'var' || pattern.type === 'const') return deepClone(pattern);
  if (pattern.type === 'op') return { type: 'op', op: pattern.op, args: pattern.args.map(a => instantiate(a, bindings)) } as OpNode;
  return { type: 'func', name: pattern.name, args: pattern.args.map(a => instantiate(a, bindings)) } as FuncNode;
}

function findPatternOccurrencesInExpr(root: Expr, pattern: Expr): Array<{ path: Path; bindings: Bindings }> {
  const res: Array<{ path: Path; bindings: Bindings }> = [];
  function rec(node: Expr, path: Path) {
    const bindings: Bindings = {};
    if (patternMatch(pattern, node, bindings)) res.push({ path: path.slice(), bindings });
    if (node.type === 'op' || node.type === 'func') node.args.forEach((ch, i) => { path.push(i); rec(ch, path); path.pop(); });
  }
  rec(root, []);
  return res;
}

////////////////////////
// Default named rewrite rules
////////////////////////
export const DEFAULT_REWRITE_RULES: Record<string, { lhs: Expr; rhs: Expr }> = {
  conj_inv: { lhs: Expr.conj(Expr.conj(Expr.var('?a'))), rhs: Expr.var('?a') },
  conj_add: { lhs: Expr.conj(Expr.add(Expr.var('?a'), Expr.var('?b'))), rhs: Expr.add(Expr.conj(Expr.var('?a')), Expr.conj(Expr.var('?b'))) },
  conj_mul: { lhs: Expr.conj(Expr.mul(Expr.var('?a'), Expr.var('?b'))), rhs: Expr.mul(Expr.conj(Expr.var('?a')), Expr.conj(Expr.var('?b'))) },
  conj_sub: { lhs: Expr.conj(Expr.sub(Expr.var('?a'), Expr.var('?b'))), rhs: Expr.sub(Expr.conj(Expr.var('?a')), Expr.conj(Expr.var('?b'))) },
  conj_div: { lhs: Expr.conj(Expr.div(Expr.var('?a'), Expr.var('?b'))), rhs: Expr.div(Expr.conj(Expr.var('?a')), Expr.conj(Expr.var('?b'))) },
  conj_neg: { lhs: Expr.conj(Expr.neg(Expr.var('?a'))), rhs: Expr.neg(Expr.conj(Expr.var('?a'))) },
  sqnorm_def: { lhs: Expr.sqnorm(Expr.var('?a')), rhs: Expr.mul(Expr.var('?a'), Expr.conj(Expr.var('?a'))) },
  re_def: { lhs: Expr.Re(Expr.var('?a')), rhs: Expr.div(Expr.add(Expr.var('?a'), Expr.conj(Expr.var('?a'))), Expr.const(2)) },
  im_def: { lhs: Expr.Im(Expr.var('?a')), rhs: Expr.div(Expr.sub(Expr.var('?a'), Expr.conj(Expr.var('?a'))), Expr.mul(Expr.const(2), Expr.var('i'))) },
  i_square: { lhs: Expr.mul(Expr.var('i'), Expr.var('i')), rhs: Expr.const(-1) },
};

////////////////////////
// Context
////////////////////////
export class Context {
  private map: Map<string, Fact> = new Map();
  clone(): Context { const c = new Context(); for (const [k, v] of this.map.entries()) c.map.set(k, deepClone(v)); return c; }
  addFact(name: string, fact: Fact) { if (this.map.has(name)) throw new Error(`fact name already present: ${name}`); this.map.set(name, deepClone(fact)); }
  setFact(name: string, fact: Fact) { this.map.set(name, deepClone(fact)); }
  getFact(name: string): Fact | undefined { return this.map.get(name); }
  has(name: string) { return this.map.has(name); }
  keys(): string[] { return Array.from(this.map.keys()); }
}

////////////////////////
// Command history records (for strict insertion-order & historical snapshots)
////////////////////////
export type RecordKind = 'start_frame' | 'cmd' | 'finalize_frame';
export interface CommandRecord {
  kind: RecordKind;
  frameId: string;
  frameName?: string; // for start_frame/finalize_frame
  parentFrameId?: string | null; // for start_frame
  goal?: Fact; // snapshot for start_frame
  cmd?: Command; // original command (for kind==='cmd')
  // resolved snapshots capture any referenced facts/expressions at execution time
  resolved?: Record<string, any>;
  ts: number;
}

type State = { goal: Fact; context: Context, explicitCompletion: boolean };

////////////////////////
// Prover (core command implementations)
////////////////////////
export class Prover {
  logger: (s: string) => void = () => {};
  rewriteRules: Record<string, { lhs: Expr; rhs: Expr }>;
  constructor(rules: Record<string, { lhs: Expr; rhs: Expr }> = DEFAULT_REWRITE_RULES) {
    this.rewriteRules = rules;
  }
  setLogger(fn: (s: string) => void) { this.logger = fn; }

  public runCommand(state: State, cmd: Command): boolean {
    if (state.explicitCompletion) { this.logger("proof complete for frame, no more steps accepted"); return false; }

    switch (cmd.cmd) {
      case '不利': return this._cmd_buli(state, cmd as CmdBuli);
      case '多能': return this._cmd_duoneng(state, cmd as CmdDuoneng);
      case '反证': return this._cmd_fanzheng(state, cmd as CmdFanzheng);
      case '再写': return this._cmd_rewrite(state, cmd as CmdRewrite);
      case '重反': return this._cmd_reverse(state, cmd as CmdReverse);
      case '确定': return this._cmd_certain(state, cmd as CmdCertain);
      default: throw new Error(`Unknown command: ${(cmd as any).cmd}`);
    }
  }

  private _cmd_buli(state: State, cmd: CmdBuli): boolean {
    const hyp = state.context.getFact(cmd.hypothesis);
    if (!hyp) { this.logger(`hypothesis not found: ${cmd.hypothesis}`); return false; }
    if (hyp.kind !== 'neq') { this.logger('不利 expects hypothesis of kind neq'); return false; }
    
    // Check if hypothesis is of form expr ≠ 0
    const isZero = hyp.rhs.type === 'const' && (hyp.rhs.value === 0 || hyp.rhs.value === '0');
    if (!isZero) {
      this.logger(`不利: right hand side of ≠ is not 0`);
      return false;
    }
    
    // New behavior: if hypothesis is expr ≠ 0, check if component must be non-zero
    if (!canProveNonZero(hyp.lhs, cmd.component)) {
      this.logger(`不利: cannot prove ${exprToReadableString(cmd.component)} ≠ 0 from ${exprToReadableString(hyp.lhs)} ≠ 0`);
      return false;
    }
    
    // Create the fact: component ≠ 0
    const newFact: Fact = { kind: 'neq', lhs: deepClone(cmd.component), rhs: Expr.const(0) };
    state.context.addFact(cmd.newName, newFact);
    this.logger(`Added non-equal fact '${cmd.newName}': ${factToReadable(newFact)}`);
    return true;
  }

  private _cmd_duoneng(state: State, cmd: CmdDuoneng): boolean {
    const goal = state.goal;
    if (goal.kind === 'eq') {
      const dens = collectDenominatorsInExpr(goal.lhs).concat(collectDenominatorsInExpr(goal.rhs));
      const needed: Expr[] = dens.filter(d => !isConstantExpr(d));
      const supplied = new Set(cmd.denomProofs || []);
      for (const name of supplied) {
        const f = state.context.getFact(name);
        if (!f) { this.logger(`denominator proof not found: ${name}`); return false; }
        if (f.kind !== 'neq') { this.logger(`denominator proof '${name}' must be an inequality`); return false; }
        if (!(f.rhs.type === 'const' && f.rhs.value === 0)) { this.logger(`denominator proof '${name}' must prove denom ≠ 0`); return false; }
      }
      for (const d of needed) {
        let matched = false;
        for (const name of supplied) {
          const f = state.context.getFact(name);
          if (f && f.kind === 'neq' && exprEquals(f.lhs, d)) { matched = true; break; }
        }
        if (!matched) { this.logger('A denominator was not proven non-zero: ' + exprToReadableString(d)); return false; }
      }
      const diff = `(${exprToMathJSStringOpaque(goal.lhs)}) - (${exprToMathJSStringOpaque(goal.rhs)})`;
      console.log("original expression", diff);
      try {
        const s = math.simplify(math.rationalize(math.simplify(diff as any)));
        const sStr = s.toString(); this.logger(`math.simplify -> ${sStr}`);
        if (sStr === '0' || sStr === '0.0') {
          state.explicitCompletion = true;
          this.logger("frame complete");
          return true;
        }
        this.logger("多能 simplify failed, can't prove with field axioms");
        console.log(s.toString());
        return false;
      } catch (e) { this.logger('多能 simplify failed: ' + (e as Error).message); return false; }
    }

    if (goal.kind === 'lt' || goal.kind === 'le' || goal.kind === 'gt' || goal.kind === 'ge') {
      return this._proveRealComparison(state, goal);
    }

    this.logger('多能 currently only supports equality and real comparison goals');
    return false;
  }

  private _proveRealComparison(state: State, goal: FactCmp): boolean {
    const direction = goal.kind === 'ge' || goal.kind === 'gt' ? 'lhs' : 'rhs';
    const diffRaw = direction === 'lhs'
      ? Expr.sub(deepClone(goal.lhs), deepClone(goal.rhs))
      : Expr.sub(deepClone(goal.rhs), deepClone(goal.lhs));

    const rewoven = rewriteKnownNonNegativeForms(diffRaw);
    const simplified = simplifyRealExpr(rewoven);
    const prepared = rewriteKnownNonNegativeForms(simplified);

    const context = state.context;
    const comparisonKind = goal.kind === 'gt' || goal.kind === 'lt' ? 'strict' : 'weak';

    const success = comparisonKind === 'weak'
      ? isExprNonNegative(prepared, context)
      : isExprPositive(prepared, context);

    if (success) {
      state.explicitCompletion = true;
      this.logger('frame complete via real comparison reasoning');
      return true;
    }

    this.logger('多能 comparison reasoning could not establish the inequality');
    return false;
  }

  private _cmd_fanzheng(state: State, cmd: CmdFanzheng): boolean {
    const h = state.context.getFact(cmd.hypName);
    if (!h) { this.logger(`反证: fact not found ${cmd.hypName}`); return false; }
    if (h.kind !== 'neq') { this.logger('反证 expects a non-equality (neq) hypothesis'); return false; }
    if (state.goal.kind !== 'neq') { this.logger('反证 expects the current goal to be an inequality (neq)'); return false; }
    const newEq: FactEq = { kind: 'eq', lhs: deepClone(state.goal.lhs), rhs: deepClone(state.goal.rhs) };
    state.context.setFact(cmd.hypName, newEq); // overwrite hypothesis
    state.goal = { kind: 'eq', lhs: deepClone(h.lhs), rhs: deepClone(h.rhs) };
    this.logger(`反证 applied: replaced '${cmd.hypName}' with ${factToReadable(newEq)}; new goal ${factToReadable(state.goal)}`);
    return true;
  }

  private _cmd_rewrite(state: State, cmd: CmdRewrite): boolean {
    const ruleName = cmd.equalityName;
    const ruleFromContext = state.context.getFact(ruleName);
    const isContextEq = !!(ruleFromContext && ruleFromContext.kind === 'eq');
    const ruleFromRegistry = (this.rewriteRules && this.rewriteRules[ruleName]);
    if (!isContextEq && !ruleFromRegistry) { this.logger(`再写: neither equality fact nor rewrite rule named '${ruleName}' found`); return false; }

    const goal = state.goal;
    if (!isBinaryFact(goal)) { this.logger('再写: goal must be a binary fact (with lhs/rhs)'); return false; }
    const goalFact = goal as FactEq | FactNeq | FactCmp;

    const occurrences: Array<{ path: Path; replaceWith: Expr }> = [];

    if (isContextEq) {
      const f = ruleFromContext as FactEq;
      const occA = findOccurrencesInExpr(goalFact.lhs, f.lhs).map(p => ({ path: ['lhs', ...p] as Path, replaceWith: deepClone(f.rhs) }));
      const occAonR = findOccurrencesInExpr(goalFact.rhs, f.lhs).map(p => ({ path: ['rhs', ...p] as Path, replaceWith: deepClone(f.rhs) }));
      occurrences.push(...occA, ...occAonR);
    }

    if (ruleFromRegistry) {
      const rule = ruleFromRegistry;
      const occLHS = findPatternOccurrencesInExpr(goalFact.lhs, rule.lhs).map(x => ({ path: ['lhs', ...x.path] as Path, replaceWith: instantiate(rule.rhs, x.bindings) }));
      const occLHS_R = findPatternOccurrencesInExpr(goalFact.rhs, rule.lhs).map(x => ({ path: ['rhs', ...x.path] as Path, replaceWith: instantiate(rule.rhs, x.bindings) }));
      occurrences.push(...occLHS, ...occLHS_R);
    }

    if (occurrences.length < (cmd.occurrence || 1)) { this.logger('再写: occurrence not found'); return false; }
    const chosen = occurrences[(cmd.occurrence || 1) - 1];
    setAtPathInFact(state.goal, chosen.path, deepClone(chosen.replaceWith));
    this.logger(`再写 applied at occurrence ${cmd.occurrence} using ${ruleName}`);
    return true;
  }

  private _cmd_reverse(state: State, cmd: CmdReverse): boolean {
    const f = state.context.getFact(cmd.oldName);
    if (!f) { this.logger(`重反: fact not found ${cmd.oldName}`); return false; }
    if (f.kind !== 'eq') { this.logger('重反 expects an equality fact'); return false; }
    const newFact: FactEq = { kind: 'eq', lhs: deepClone(f.rhs), rhs: deepClone(f.lhs) };
    state.context.addFact(cmd.newName, newFact); this.logger(`重反: added ${cmd.newName} = ${factToReadable(newFact)}`); return true;
  }

  private _cmd_certain(state: State, _cmd: CmdCertain): boolean {
    const goal = state.goal; if (goal.kind !== 'eq') { this.logger('确定 expects an equality goal'); return false; }
    if (!isConstantExpr(goal.lhs) || !isConstantExpr(goal.rhs)) { this.logger('确定: not both sides constant'); return false; }
    try {
      const diff = `(${exprToMathJSStringReal(goal.lhs)}) - (${exprToMathJSStringReal(goal.rhs)})`;
      const s = math.simplify(diff as any);
      const sStr = s.toString(); this.logger(`确定: simplify -> ${sStr}`);
      if (sStr === '0' || sStr === '0.0') {
        this.logger("frame complete");
        state.explicitCompletion = true;
        return true;
      }
      return false;
    } catch (e) { this.logger('确定 simplify failed: ' + (e as Error).message); return false; }
  }

  public checkGoalProved(state: State): boolean {
    if (state.explicitCompletion) {
      console.log("hooray! it's an explicit completion");
      return true;
    }
    const goal = state.goal;
    switch (goal.kind) {
      case 'eq': {
        if (exprEquals(goal.lhs, goal.rhs)) return true;
        for (const k of state.context.keys()) {
          const f = state.context.getFact(k)!;
          if (f.kind === 'eq' && factEquals(f, goal)) return true;
        }
        return false;
      }
      case 'neq':
      case 'lt':
      case 'le':
      case 'gt':
      case 'ge': {
        for (const k of state.context.keys()) {
          const f = state.context.getFact(k)!;
          if (f.kind === goal.kind && factEquals(f, goal)) return true;
        }
        return false;
      }
      case 'forall':
      case 'exists': {
        for (const k of state.context.keys()) {
          const f = state.context.getFact(k)!;
          if (f.kind === goal.kind && factEquals(f, goal)) return true;
        }
        return false;
      }
      default:
        return false;
    }
  }
}

////////////////////////
// Helpers & Readable
////////////////////////
function sortToSymbol(sort: Sort): string { return sort === 'real' ? 'ℝ' : 'ℂ'; }

export function factToReadable(f: Fact): string {
  switch (f.kind) {
    case 'eq':
      return `${exprToReadableString(f.lhs)} = ${exprToReadableString(f.rhs)}`;
    case 'neq':
      return `${exprToReadableString(f.lhs)} ≠ ${exprToReadableString(f.rhs)}`;
    case 'lt':
      return `${exprToReadableString(f.lhs)} < ${exprToReadableString(f.rhs)}`;
    case 'le':
      return `${exprToReadableString(f.lhs)} ≤ ${exprToReadableString(f.rhs)}`;
    case 'gt':
      return `${exprToReadableString(f.lhs)} > ${exprToReadableString(f.rhs)}`;
    case 'ge':
      return `${exprToReadableString(f.lhs)} ≥ ${exprToReadableString(f.rhs)}`;
    case 'forall': {
      const vars = f.vars.map(v => `${v.name}:${sortToSymbol(v.sort)}`).join(', ');
      return `∀ ${vars}. (${factToReadable(f.body)})`;
    }
    case 'exists': {
      const vars = f.vars.map(v => `${v.name}:${sortToSymbol(v.sort)}`).join(', ');
      return `∃ ${vars}. (${factToReadable(f.body)})`;
    }
  }
  return '';
}
export function exprToReadableString(e: Expr): string {
  if (e.type === 'var') return e.name; if (e.type === 'const') return String(e.value);
  if (e.type === 'op') {
    if (e.op === 'add') return e.args.map(exprToReadableString).join(' + ');
    if (e.op === 'mul') return e.args.map(exprToReadableString).join(' * ');
    if (e.op === 'div') return `(${exprToReadableString(e.args[0])} / ${exprToReadableString(e.args[1])})`;
    if (e.op === 'sub') return `(${exprToReadableString(e.args[0])} - ${exprToReadableString(e.args[1])})`;
    if (e.op === 'neg') return `(-${exprToReadableString(e.args[0])})`;
  }
  if (e.type === 'func') {
    if (e.name === 'real_to_complex') return `ℂ(${e.args.map(exprToReadableString).join(',')})`;
    return `${e.name}(${e.args.map(exprToReadableString).join(',')})`;
  }
  return JSON.stringify(e);
}

export function collectVarNames(f: Fact): string[] {
  const s = new Set<string>();
  function recExpr(n: Expr) {
    if (n.type === 'var') s.add(n.name);
    else if (n.type === 'op' || n.type === 'func') n.args.forEach(recExpr);
  }
  function recFact(fact: Fact) {
    switch (fact.kind) {
      case 'eq':
      case 'neq':
      case 'lt':
      case 'le':
      case 'gt':
      case 'ge':
        recExpr(fact.lhs); recExpr(fact.rhs); break;
      case 'forall':
      case 'exists':
        fact.vars.forEach(v => s.add(v.name));
        recFact(fact.body);
        break;
    }
  }
  recFact(f);
  return [...s];
}

////////////////////////
// Real inequality reasoning helpers
////////////////////////

function isZeroLikeConstant(v: string | number): boolean {
  if (typeof v === 'number') return Math.abs(v) === 0;
  if (typeof v === 'string') {
    if (v.trim() === '') return false;
    if (v.includes('/')) {
      const [n, d] = v.split('/').map(part => Number(part.trim()));
      if (!Number.isFinite(n) || !Number.isFinite(d) || d === 0) return false;
      return n === 0;
    }
    const parsed = Number(v);
    return Number.isFinite(parsed) && parsed === 0;
  }
  return false;
}

function parseNumericValue(v: string | number): number | null {
  if (typeof v === 'number') {
    return Number.isFinite(v) ? v : null;
  }
  if (typeof v === 'string') {
    if (v.includes('/')) {
      const [n, d] = v.split('/').map(part => Number(part.trim()));
      if (!Number.isFinite(n) || !Number.isFinite(d) || d === 0) return null;
      return n / d;
    }
    const parsed = Number(v);
    if (Number.isFinite(parsed)) return parsed;
    try {
      const evaluated = math.evaluate(v);
      if (typeof evaluated === 'number' && Number.isFinite(evaluated)) return evaluated;
    } catch (e) {
      // fallthrough
    }
  }
  return null;
}

function isPositiveConstant(v: string | number): boolean {
  const parsed = parseNumericValue(v);
  return parsed !== null && parsed > 0;
}

function isNegativeConstant(v: string | number): boolean {
  const parsed = parseNumericValue(v);
  return parsed !== null && parsed < 0;
}

function isZeroExprLiteral(e: Expr): boolean {
  return e.type === 'const' && isZeroLikeConstant(e.value);
}

function collectVarSorts(expr: Expr, acc: Record<string, Sort>): void {
  if (expr.type === 'var') {
    acc[expr.name] = expr.sort;
    return;
  }
  if (expr.type === 'op' || expr.type === 'func') {
    expr.args.forEach(arg => collectVarSorts(arg, acc));
  }
}

function mathNodeToExpr(node: any, varSorts: Record<string, Sort>): Expr {
  if (!node) throw new Error('invalid math node');
  if (node.isParenthesisNode) {
    return mathNodeToExpr(node.content, varSorts);
  }
  if (node.isSymbolNode) {
    const name: string = node.name;
    const sort = varSorts[name] || 'real';
    return Expr.var(name, sort);
  }
  if (node.isConstantNode) {
    const value = node.value as string;
    const numeric = parseNumericValue(value);
    return Expr.const(numeric !== null ? numeric : value, 'real');
  }
  if (node.isOperatorNode) {
    const op = node.op;
    const args = node.args.map((a: any) => mathNodeToExpr(a, varSorts));
    if (op === '+') return Expr.add(...args);
    if (op === '-') {
      if (args.length === 1) return Expr.neg(args[0]);
      if (args.length === 2) return Expr.sub(args[0], args[1]);
      let current = args[0];
      for (let i = 1; i < args.length; i++) current = Expr.sub(current, args[i]);
      return current;
    }
    if (op === '*') return Expr.mul(...args);
    if (op === '/') {
      if (args.length !== 2) throw new Error('division expects two arguments');
      return Expr.div(args[0], args[1]);
    }
    if (op === '^') {
      if (args.length !== 2) throw new Error('pow expects two arguments');
      return Expr.pow(args[0], args[1]);
    }
  }
  if (node.isFunctionNode) {
    const fnName: string = node.fn?.name || node.name;
    const args = node.args.map((a: any) => mathNodeToExpr(a, varSorts));
    return Expr.func(fnName, args, undefined);
  }
  throw new Error(`Unsupported mathjs node type: ${node.type}`);
}

function simplifyRealExpr(expr: Expr): Expr {
  const exprStr = exprToMathJSStringReal(expr);
  const varSorts: Record<string, Sort> = {};
  collectVarSorts(expr, varSorts);
  try {
    const simplified = math.simplify(exprStr as any);
    return mathNodeToExpr(simplified, varSorts);
  } catch (e) {
    return deepClone(expr);
  }
}

function rewriteAMGM3(expr: Expr): Expr | null {
  if (expr.type === 'op' && expr.op === 'sub') {
    const lhs = expr.args[0];
    const rhs = expr.args[1];
    if (lhs.type === 'op' && lhs.op === 'pow' && lhs.args.length === 2) {
      const base = lhs.args[0];
      const exponent = lhs.args[1];
      const exponentConst = exponent.type === 'const' ? parseNumericValue(exponent.value) : null;
      if (exponentConst === 3) {
        if (base.type === 'op' && base.op === 'div' && base.args.length === 2) {
          const numerator = base.args[0];
          const denominator = base.args[1];
          if (denominator.type === 'const' && parseNumericValue(denominator.value) === 3) {
            if (numerator.type === 'op' && numerator.op === 'add' && numerator.args.length === 3) {
              const [a, b, c] = numerator.args.map(arg => deepClone(arg));
              if (rhs.type === 'op' && rhs.op === 'mul' && rhs.args.length === 3) {
                const [r1, r2, r3] = rhs.args;
                if (exprEquals(r1, numerator.args[0]) && exprEquals(r2, numerator.args[1]) && exprEquals(r3, numerator.args[2])) {
                  return buildAMGM3Decomposition(a, b, c);
                }
              }
            }
          }
        }
      }
    }
  }
  if (expr.type === 'op' && expr.op === 'div' && expr.args.length === 2) {
    const numerator = expr.args[0];
    const denominator = expr.args[1];
    if (denominator.type === 'const' && parseNumericValue(denominator.value) === 27) {
      if (numerator.type === 'op' && numerator.op === 'sub' && numerator.args.length === 2) {
        const lhs = numerator.args[0];
        const rhs = numerator.args[1];
        if (lhs.type === 'op' && lhs.op === 'pow' && lhs.args.length === 2) {
          const base = lhs.args[0];
          const exponent = lhs.args[1];
          const exponentConst = exponent.type === 'const' ? parseNumericValue(exponent.value) : null;
          if (exponentConst === 3 && base.type === 'op' && base.op === 'add' && base.args.length === 3) {
            if (rhs.type === 'op' && rhs.op === 'mul' && rhs.args.length === 3) {
              const [a, b, c] = base.args.map(arg => deepClone(arg));
              const [r1, r2, r3] = rhs.args;
              if (exprEquals(r1, a) && exprEquals(r2, b) && exprEquals(r3, c)) {
                return Expr.div(buildAMGM3Decomposition(a, b, c), Expr.const(27));
              }
            }
          }
        }
      }
    }
  }
  return null;
}

function buildAMGM3Decomposition(a: Expr, b: Expr, c: Expr): Expr {
  const sumABC = Expr.add(deepClone(a), deepClone(b), deepClone(c));
  const sqAB = Expr.pow(Expr.sub(deepClone(a), deepClone(b)), Expr.const(2));
  const sqBC = Expr.pow(Expr.sub(deepClone(b), deepClone(c)), Expr.const(2));
  const sqCA = Expr.pow(Expr.sub(deepClone(c), deepClone(a)), Expr.const(2));
  const sumSquares = Expr.add(sqAB, sqBC, sqCA);

  const mixTerms = Expr.add(
    Expr.mul(Expr.pow(Expr.sub(deepClone(a), deepClone(b)), Expr.const(2)), deepClone(c)),
    Expr.mul(Expr.pow(Expr.sub(deepClone(b), deepClone(c)), Expr.const(2)), deepClone(a)),
    Expr.mul(Expr.pow(Expr.sub(deepClone(c), deepClone(a)), Expr.const(2)), deepClone(b))
  );

  const numerator = Expr.add(
    Expr.mul(deepClone(sumABC), sumSquares),
    Expr.mul(Expr.const(6), mixTerms)
  );

  return Expr.div(numerator, Expr.const(54));
}

function rewriteKnownNonNegativeForms(expr: Expr): Expr {
  const rewritten = rewriteAMGM3(expr);
  if (rewritten) return rewriteKnownNonNegativeForms(rewritten);
  if (expr.type === 'op') {
    return { ...expr, args: expr.args.map(arg => rewriteKnownNonNegativeForms(arg)) } as OpNode;
  }
  if (expr.type === 'func') {
    return { ...expr, args: expr.args.map(arg => rewriteKnownNonNegativeForms(arg)) } as FuncNode;
  }
  return expr;
}

function contextHasComparison(context: Context, expr: Expr, kind: 'ge' | 'gt' | 'le' | 'lt'): boolean {
  for (const name of context.keys()) {
    const fact = context.getFact(name);
    if (!fact) continue;
    if (fact.kind === kind) {
      if ((kind === 'ge' || kind === 'gt') && exprEquals(fact.lhs, expr) && isZeroExprLiteral(fact.rhs)) return true;
      if ((kind === 'le' || kind === 'lt') && isZeroExprLiteral(fact.lhs) && exprEquals(fact.rhs, expr)) return true;
    }
  }
  return false;
}

function contextHasEqualityZero(context: Context, expr: Expr): boolean {
  for (const name of context.keys()) {
    const fact = context.getFact(name);
    if (!fact) continue;
    if (fact.kind === 'eq') {
      if (exprEquals(fact.lhs, expr) && isZeroExprLiteral(fact.rhs)) return true;
      if (exprEquals(fact.rhs, expr) && isZeroExprLiteral(fact.lhs)) return true;
    }
  }
  return false;
}

function getExprMemoKey(prefix: string, expr: Expr): string {
  return prefix + JSON.stringify(expr);
}

function isExprNonNegative(expr: Expr, context: Context, memo = new Map<string, boolean>()): boolean {
  const key = getExprMemoKey('nonneg:', expr);
  if (memo.has(key)) return memo.get(key)!;

  let result = false;
  if (isZeroExprLiteral(expr)) result = true;
  else if (contextHasComparison(context, expr, 'ge') || contextHasComparison(context, expr, 'gt')) result = true;
  else if (expr.type === 'const') result = !isNegativeConstant(expr.value);
  else if (expr.type === 'func') {
    if (expr.name === 'sqnorm') result = true;
    else result = expr.args.every(arg => isExprNonNegative(arg, context, memo));
  } else if (expr.type === 'op') {
    switch (expr.op) {
      case 'add':
        result = expr.args.every(arg => isExprNonNegative(arg, context, memo));
        break;
      case 'mul':
        result = expr.args.every(arg => isExprNonNegative(arg, context, memo));
        break;
      case 'div':
        result = expr.args.length === 2 && isExprNonNegative(expr.args[0], context, memo) && isExprPositive(expr.args[1], context, memo);
        break;
      case 'neg':
        result = isExprNonPositive(expr.args[0], context, memo);
        break;
      case 'pow': {
        const exponent = expr.args[1];
        if (exponent.type === 'const') {
          const expVal = parseNumericValue(exponent.value);
          if (expVal !== null && Number.isInteger(expVal) && expVal % 2 === 0 && expVal >= 0) {
            result = true;
          } else if (expVal !== null && expVal > 0 && Number.isInteger(expVal)) {
            result = isExprNonNegative(expr.args[0], context, memo);
          }
        }
        break;
      }
      default:
        result = false;
    }
  }

  memo.set(key, result);
  return result;
}

function isExprNonPositive(expr: Expr, context: Context, memo = new Map<string, boolean>()): boolean {
  const key = getExprMemoKey('nonpos:', expr);
  if (memo.has(key)) return memo.get(key)!;

  let result = false;
  if (isZeroExprLiteral(expr)) result = true;
  else if (contextHasComparison(context, expr, 'le') || contextHasComparison(context, expr, 'lt')) result = true;
  else if (expr.type === 'const') result = !isPositiveConstant(expr.value);
  else if (expr.type === 'op' && expr.op === 'neg') result = isExprNonNegative(expr.args[0], context, memo);
  else if (expr.type === 'op' && expr.op === 'mul') {
    // product is non-positive if each factor is non-positive and the count of strictly negative factors is odd
    let negativeCount = 0;
    let determinate = true;
    for (const arg of expr.args) {
      if (isExprNegative(arg, context, memo)) negativeCount++;
      else if (isExprNonNegative(arg, context, memo) && !isExprPositive(arg, context, memo)) {
        // zero or non-negative but not positive
      } else if (isExprNonPositive(arg, context, memo)) {
        // ok, keep
      } else {
        determinate = false;
        break;
      }
    }
    if (determinate) {
      result = negativeCount % 2 === 1;
    }
  }
  memo.set(key, result);
  return result;
}

function isExprNegative(expr: Expr, context: Context, memo = new Map<string, boolean>()): boolean {
  const key = getExprMemoKey('neg:', expr);
  if (memo.has(key)) return memo.get(key)!;
  let result = false;
  if (contextHasComparison(context, expr, 'lt')) result = true;
  else if (expr.type === 'const') result = isNegativeConstant(expr.value);
  else if (expr.type === 'op' && expr.op === 'neg') result = isExprPositive(expr.args[0], context, memo);
  memo.set(key, result);
  return result;
}

function isExprPositive(expr: Expr, context: Context, memo = new Map<string, boolean>()): boolean {
  const key = getExprMemoKey('pos:', expr);
  if (memo.has(key)) return memo.get(key)!;

  let result = false;
  if (contextHasComparison(context, expr, 'gt')) result = true;
  else if (expr.type === 'const') result = isPositiveConstant(expr.value);
  else if (expr.type === 'op') {
    switch (expr.op) {
      case 'mul': {
        let hasPositive = false;
        for (const arg of expr.args) {
          if (!isExprNonNegative(arg, context, memo)) { result = false; memo.set(key, result); return result; }
          if (isExprPositive(arg, context, memo)) hasPositive = true;
          if (isZeroExprLiteral(arg)) { result = false; memo.set(key, result); return result; }
        }
        result = hasPositive;
        break;
      }
      case 'div':
        result = expr.args.length === 2 && isExprPositive(expr.args[0], context, memo) && isExprPositive(expr.args[1], context, memo);
        break;
      case 'add': {
        let hasPositive = false;
        for (const arg of expr.args) {
          if (!isExprNonNegative(arg, context, memo)) { result = false; memo.set(key, result); return result; }
          if (isExprPositive(arg, context, memo)) hasPositive = true;
        }
        result = hasPositive;
        break;
      }
      case 'pow': {
        const base = expr.args[0];
        const exponent = expr.args[1];
        if (exponent.type === 'const') {
          const expVal = parseNumericValue(exponent.value);
          if (expVal !== null && Number.isInteger(expVal) && expVal > 0) {
            if (expVal % 2 === 0) {
              result = isExprNonNegative(base, context, memo) && !isZeroExprLiteral(base) && !contextHasEqualityZero(context, base);
            } else {
              result = isExprPositive(base, context, memo);
            }
          }
        }
        break;
      }
      case 'neg':
        result = isExprNegative(expr.args[0], context, memo);
        break;
      default:
        result = false;
    }
  } else if (expr.type === 'func' && expr.name === 'sqnorm') {
    result = !contextHasEqualityZero(context, expr.args[0]);
  }

  memo.set(key, result);
  return result;
}

////////////////////////
// Exports
////////////////////////
export default { Expr, Prover, Context, DEFAULT_REWRITE_RULES };
