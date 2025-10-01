import { ProofSession } from './proof-session.js';
import { Expr } from './prover-core.js';

console.log('=== AM-GM Inequality for three non-negative reals ===');

const a = Expr.realVar('a');
const b = Expr.realVar('b');
const c = Expr.realVar('c');

const nonNegAssumptions = {
  a_nonneg: Expr.ge(a, Expr.const(0)),
  b_nonneg: Expr.ge(b, Expr.const(0)),
  c_nonneg: Expr.ge(c, Expr.const(0)),
};

const goal = Expr.ge(
  Expr.pow(
    Expr.div(Expr.add(a, b, c), Expr.const(3)),
    Expr.const(3)
  ),
  Expr.mul(a, b, c)
);

const session = new ProofSession(goal, {
  hypotheses: nonNegAssumptions,
  logger: (msg: string) => console.log(msg)
});

console.log('Goal:', goal);

const success = session.runCommand({
  cmd: '多能'
});

if (success && session.isComplete()) {
  console.log('\n🎉 PROOF COMPLETED! 🎉');
  console.log('Established AM-GM: ((a+b+c)/3)^3 ≥ a·b·c under non-negative assumptions.');
} else {
  console.log('\n❌ Proof attempt failed.');
}

console.log('\nFinal status:', session.isComplete());
console.log('Session summary:', session.getSummary());
