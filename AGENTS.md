# AGENTS.md — Mechanized Metatheory 2

> For the full architectural report, see [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md).

## Project Overview

A Coq formalization (~12,100 lines) of programming language metatheory using logical relations. The central design is a **generic Abstract Binding Tree (ABT) framework** (`abt.v` + `abtutil.v`) that provides de Bruijn variable binding, shifting, and capture-avoiding substitution once, for any language. Client languages obtain substitution lemmas for free by proving a syntactic isomorphism to the ABT representation.

**Languages formalized**: STLC, System F, STLC with mutable state, linear lambda calculus, ordered sequent calculus.

**Semantic models**: Unary logical relations (termination), binary logical relations (contextual equivalence), candidate models for polymorphism.

## Building

```
make        # build all
make clean  # clean
```

No external dependencies — Coq standard library only. All modules live in namespace `mm`.

## File Map

| Layer | Files | Purpose |
|-------|-------|---------|
| Infrastructure | `util.v`, `map.v` | List lemmas, tactics, ordered maps |
| ABT framework | `abt.v`, `abtutil.v` | Generic binding, substitution, well-formedness |
| STLC | `stlc.v`, `stlc_unary.v`, `stlc_binary.v`, `stlc_state.v` | Simply typed lambda calculus + extensions |
| System F | `f.v`, `f_unary.v`, `f_binary.v`, `f_combined.v` | Polymorphic lambda calculus |
| Substructural | `linear.v`, `ordered_sequent.v` | Linear types, ordered logic |

Compilation order is defined in `_CoqProject`. Files must be listed after their dependencies.

## Key Dependency Chain

```
util.v → abt.v → abtutil.v → {stlc.v, f.v, f_combined.v, linear.v}
                                  ↓         ↓
                           stlc_*.v      f_*.v

map.v → stlc_state.v
util.v → ordered_sequent.v
```

Modifying `abt.v`, `abtutil.v`, or `util.v` triggers recompilation of most downstream files.

## Adding a New Language

1. Create a `.v` file importing `util`, `abt`, `abtutil`.
2. Define an `OPERATOR` module (operators + arities as lists of valences).
3. Instantiate `abt.abt` with your operators.
4. Define a concrete AST inductive type.
5. Implement `SYNTAX_BASIS`: write `to_abt`/`of_abt` and prove the isomorphism.
6. Apply `abt_util` to get substitution lemmas for free.
7. Define `value`, `step`, and `has_type` modules.
8. Add the file to `_CoqProject` in dependency order.

Use `stlc.v` as the simplest reference implementation.

## Adding a New Logical Relation

1. Create a `.v` file importing `util` and the target language module.
2. Define `terminating` (unary: one expression; binary: a pair).
3. Define value relation `V` by recursion on types.
4. Define expression relation `E` as `terminating(V ty)`.
5. Prove `V_value`, `V_closed`, `V_E`, `E_step`.
6. Prove the fundamental theorem by induction on typing derivations.

Use `stlc_unary.v` (240 lines) as the simplest reference.

## Common Pitfalls

- **Bogus default in `of_abt`**: The `| _ => var 0` catch-all handles non-well-sorted ABT terms. Do not remove it.
- **De Bruijn shifting**: Under a binder of valence `v`, the cutoff must increase by `v`.
- **`ws` vs `wf`**: `ws` checks structural arity matching; `wf` checks variable scoping. They are independent.
- **`_CoqProject` order matters**: Files must appear after all their dependencies.

## Code Style

- Module names: short, lowercase (`expr`, `type`, `step`, `value`).
- Operator modules: suffixed with `op` (`exprop`, `tyop`).
- ABT bridge modules: `*_abt`, `*_ast`, `*_basis`.
- Proofs: tactic-based, using `break_match`, `invc`, `forward` from `util.v`.
- No separate test suite — `make` succeeding is the test.
