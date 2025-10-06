# Chinese Theorem Prover MCP Server
![](architecture.svg)

An MCP (Model Context Protocol) server providing access to a mathematical theorem prover that uses Chinese command names. This system allows formal mathematical proofs through algebraic manipulation and logical reasoning.

## Installation

```bash
npm install
npm run build
```

## Running the Server

```bash
npm start
```

Or for development with hot-reload:
```bash
npm run dev
```

## Batch Mode Validation

The system supports batch mode processing using JSONL files:

```bash
# Run batch validation
npm run batch-validate input.jsonl proof.jsonl

# Example with provided samples  
npm run batch-validate examples/simple_input.jsonl examples/simple_proof.jsonl
```

**Batch Mode Features:**
- **Input File**: JSONL with hypotheses and goal
- **Proof File**: JSONL with sequence of proof commands
- **Error Reporting**: Detailed validation and execution errors
- **Evaluation Score**: Tuple (error_count, proved) for automated assessment

For detailed batch mode documentation, see `docs/BatchModeSemantics.md` and `examples/README.md`.

## Overview

The Chinese Theorem Prover is a formal proof system where:
- **Facts** are mathematical statements (equations or inequalities)
- **Proofs** are sequences of commands that transform goals into proven facts
- **Commands** use Chinese names that describe their mathematical function

## Core Concepts

### Facts
- **Equality (eq)**: States that two expressions are equal (e.g., `x + 1 = 5`)
- **Disequality (neq)**: States that two expressions are not equal (e.g., `x ≠ 0`)
- **Real comparisons (lt/le/gt/ge)**: Strict and non-strict inequalities over real-sorted expressions
- **Quantifiers (forall/exists)**: Universally or existentially quantify real or complex variables within a fact

Every variable or constant belongs to one of two sorts: **real** (`ℝ`) or **complex** (`ℂ`). Use `Expr.realVar('x')` / `Expr.complexVar('z')` (and their `Expr.realConst` counterparts) to construct explicitly sorted expressions. When a real term needs to live in the complex sort, inject it with `Expr.toComplex(realExpr)`, which corresponds to the canonical embedding ℝ → ℂ.

### Expressions
Expressions are built from:
- **Variables**: Named symbols like `x`, `y`, `a`
- **Constants**: Numbers like `0`, `1`, `-5`, or special values like `i`
- **Operations**: `add` (+), `sub` (-), `mul` (*), `div` (/), `neg` (-), `pow` (^)
- **Functions**: `conj` (conjugate), `Re` (real part), `Im` (imaginary part), `sqnorm` (squared norm)
- **Sort bridge**: `toComplex` injects real expressions into the complex sort

### Commands (Chinese Names)

1. **不利 (bùlì)** - "Unfavorable"
   - Proves a component is non-zero from a product/quotient inequality
   - Example: From `a * b / c ≠ 0`, prove `b ≠ 0`

2. **多能 (duōnéng)** - "Versatile"
   - Uses algebraic simplification to prove equations and real-sorted inequalities
   - Automatically simplifies both sides and checks equivalence
   - For `≤`/`≥` goals it rewrites the difference to a sum/product of non-negative terms and checks sign conditions using the current context (e.g. `x ≥ 0` facts)

3. **反证 (fǎnzhèng)** - "Contradiction"
   - Proof by contradiction
   - Swaps goal inequality with hypothesis inequality

4. **再写 (zàixiě)** - "Rewrite"
   - Substitutes expressions using equalities or rewrite rules
   - Has built-in rules for complex conjugates and functions

5. **重反 (chóngfǎn)** - "Reverse"
   - Creates a new equality with reversed sides
   - From `a = b`, creates `b = a`

6. **确定 (quèdìng)** - "Confirm"
   - Verifies equations with only constant values
   - Numerically evaluates both sides

## MCP Tools

### Session Management
- `create_session`: Initialize a new proof session
- `add_fact`: Add a mathematical fact to the global context
- `list_facts`: List all available facts in a session

### Proof Construction
- `start_proof`: Begin proving a new fact (creates a frame)
- `finalize_proof`: Complete a proof and add the fact to context
- `get_frame_state`: Check the current state of a proof

### Proof Commands
- `apply_buli`: Apply the 不利 command
- `apply_duoneng`: Apply the 多能 command
- `apply_fanzheng`: Apply the 反证 command
- `apply_rewrite`: Apply the 再写 command
- `apply_reverse`: Apply the 重反 command
- `apply_certain`: Apply the 确定 command

### Utilities
- `serialize_proof`: Export the complete proof as a formatted script
- `list_rewrite_rules`: Show available built-in rewrite rules

### Real inequality reasoning

The prover recognises several patterns that reduce inequalities to sums of obviously non-negative terms. Supply hypotheses such as `Expr.ge(Expr.realVar('a'), Expr.const(0))` so the checker can confirm positivity of factors and sums. The reasoning engine currently understands:

- Even powers (e.g. `(a - b)^2`) are non-negative.
- Products/divisions of non-negative expressions remain non-negative provided denominators are strictly positive.
- Sums of non-negative expressions stay non-negative.
- The AM-GM specific identity `((a + b + c)/3)^3 - a*b*c = ((a+b+c)((a-b)^2 + (b-c)^2 + (c-a)^2) + 6[(a-b)^2 c + (b-c)^2 a + (c-a)^2 b]) / 54`, which the prover synthesises automatically before running the non-negativity checks.

See `am_gm_example.ts` for a full script that proves the three-variable AM-GM inequality under non-negativity assumptions.

## Example Workflow

1. **Create a session**
```json
{
  "tool": "create_session",
  "arguments": {
    "initial_facts": [
      {
        "name": "given",
        "fact": {
          "kind": "neq",
          "lhs": {"type": "op", "op": "mul", "args": [
            {"type": "var", "name": "x"},
            {"type": "var", "name": "y"}
          ]},
          "rhs": {"type": "const", "value": 0}
        }
      }
    ]
  }
}
```

2. **Start a proof**
```json
{
  "tool": "start_proof",
  "arguments": {
    "session_id": "session_1",
    "name": "x_nonzero",
    "goal": {
      "kind": "neq",
      "lhs": {"type": "var", "name": "x"},
      "rhs": {"type": "const", "value": 0}
    }
  }
}
```

3. **Apply commands**
```json
{
  "tool": "apply_buli",
  "arguments": {
    "session_id": "session_1",
    "frame_id": "frame_1",
    "new_name": "x_neq_0",
    "component": {"type": "var", "name": "x"},
    "hypothesis": "given"
  }
}
```

4. **Finalize and export**
```json
{
  "tool": "finalize_proof",
  "arguments": {
    "session_id": "session_1",
    "frame_id": "frame_1"
  }
}
```

## Expression Building Examples

### Complex variable
```json
{"type": "var", "name": "z", "sort": "complex"}
```

### Real constant
```json
{"type": "const", "value": 5, "sort": "real"}
```

### Addition: x + y (real variables)
```json
{
  "type": "op",
  "op": "add",
  "args": [
    {"type": "var", "name": "x", "sort": "real"},
    {"type": "var", "name": "y", "sort": "real"}
  ]
}
```

### Function: conj(z)
```json
{
  "type": "func",
  "name": "conj",
  "sort": "complex",
  "args": [{"type": "var", "name": "z", "sort": "complex"}]
}
```

### Real-to-complex bridge
```json
{
  "type": "func",
  "name": "real_to_complex",
  "sort": "complex",
  "args": [{"type": "var", "name": "x", "sort": "real"}]
}
```

### Quantified statement: ∀ x:ℝ. x < 1
```json
{
  "kind": "forall",
  "vars": [{"name": "x", "sort": "real"}],
  "body": {
    "kind": "lt",
    "lhs": {"type": "var", "name": "x", "sort": "real"},
    "rhs": {"type": "const", "value": 1, "sort": "real"}
  }
}
```

## Built-in Rewrite Rules

- `conj_inv`: conj(conj(a)) = a
- `conj_add`: conj(a + b) = conj(a) + conj(b)
- `conj_mul`: conj(a * b) = conj(a) * conj(b)
- `conj_sub`: conj(a - b) = conj(a) - conj(b)
- `conj_div`: conj(a / b) = conj(a) / conj(b)
- `conj_neg`: conj(-a) = -conj(a)
- `sqnorm_def`: sqnorm(a) = a * conj(a)
- `re_def`: Re(a) = (a + conj(a)) / 2
- `im_def`: Im(a) = (a - conj(a)) / 2
- `i_square`: i * i = -1

## Notes

- Proofs can be nested (sub-proofs within proofs)
- The system maintains a chronological history for accurate serialization
- Incomplete proofs are commented out when serialized
- All referenced facts are automatically included as seeds in exports
