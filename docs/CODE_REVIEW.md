# Code Review: mechanized-metatheory2

## Overview

This report is a thorough code review of the `mechanized-metatheory2` Coq formalization project. It covers code quality, proof engineering, architectural decisions, duplication, and — in particular — opportunities to replace hand-rolled infrastructure with Coq's standard library or well-known community packages.

**Scope**: All 14 `.v` files (~12,100 lines total), the build system, and project organization.

---

## Table of Contents

1. [Standard Library Overlap Analysis](#1-standard-library-overlap-analysis)
2. [Code Quality Findings](#2-code-quality-findings)
3. [Architecture Review](#3-architecture-review)
4. [Proof Engineering Review](#4-proof-engineering-review)
5. [Duplication and Redundancy](#5-duplication-and-redundancy)
6. [Build and Project Organization](#6-build-and-project-organization)
7. [Recommendations Summary](#7-recommendations-summary)

---

## 1. Standard Library Overlap Analysis

This is the most substantial finding. `util.v` (1,044 lines) and `map.v` (738 lines) together account for ~15% of the codebase, and significant portions reimplement functionality available in Coq's standard library (8.12+) or the well-established `coq-stdpp` and `coq-ext-lib` packages.

### 1.1. `util.v` — Direct Stdlib Equivalents

| Custom Definition (util.v) | Stdlib Equivalent | Since |
|---|---|---|
| `nth_error_map` (lines 18–27) | `List.nth_error_map` / `List.map_nth_error` | Coq 8.13 |
| `Forall_map` (lines 29–38) | `List.Forall_map` / `Forall_map_iff` | Coq 8.12 |
| `Forall2_length` (lines 194–200) | `List.Forall2_length` | Coq 8.10 |
| `Forall_app` (lines 271–279) | `List.Forall_app` | Coq 8.10 |
| `Forall2_impl` (lines 244–252) | `List.Forall2_impl` (or via `Forall2_mono`) | Coq 8.12 |
| `nth_error_app1` (lines 157–170) | `List.nth_error_app1` | Coq 8.5 |
| `nth_error_app2` (lines 172–181) | `List.nth_error_app2` | Coq 8.5 |
| `Forall_nth_error` (lines 183–192) | `List.Forall_nth` / `Forall_forall` + `nth_error_In` | Coq 8.5 |
| `pair_eq_dec` (lines 202–209) | `Coq.Classes.DecidableClass` or `prod_eq_dec` pattern | standard |
| `app_comm_cons'` (lines 263–269) | `List.app_assoc` (the equivalence is immediate via rewrite) | Coq 8.0 |

**Impact**: ~120 lines of `util.v` could be eliminated by depending on Coq 8.13+ stdlib lemmas.

### 1.2. `util.v` — Equivalents in coq-stdpp or coq-ext-lib

| Custom Definition | Package Equivalent |
|---|---|
| `Forall2_nth_error1`, `Forall2_nth_error2` | `stdpp.list.Forall2_lookup_l`, `Forall2_lookup_r` |
| `Forall2_map_l`, `Forall2_map_r`, `Forall2_map` | `stdpp.list.Forall2_fmap_l`, `Forall2_fmap_r` |
| `Forall_from_nth` | `stdpp.list.Forall_lookup` (reverse direction) |
| `Forall2_from_forall` | `stdpp.list.Forall2_lookup` construction |
| `map_inj` | `stdpp.list.fmap_inj` |

**Impact**: An additional ~80 lines could be eliminated if `coq-stdpp` were adopted. However, this is a heavy dependency and the project's current zero-dependency posture has value — see tradeoff analysis below.

### 1.3. `util.v` — Legitimately Novel Definitions

These have no direct stdlib equivalent and are justified:

| Definition | Lines | Justification |
|---|---|---|
| `Forall3` + lemmas (310–431) | ~120 | Ternary Forall has no stdlib equivalent. Used by binary logical relations for context splitting. |
| `partial_zip` module (648–789) | ~140 | Domain-specific partial zip with associativity/commutativity. No stdlib analog. |
| `partial_fold_left` module (791–876) | ~85 | Partial (option-returning) fold with commutation lemmas. Unique to this project. |
| `project` + lemmas (878–940) | ~60 | Projection through option masks. Domain-specific. |
| `nth_set` + lemmas (603–635) | ~30 | Pointwise list update. `List.replace` exists since Coq 8.18 but with different semantics. |
| `splice` (637–645) | ~10 | List splicing. No stdlib equivalent. |
| `nth_error_shift`, `app_inv`, `app_middle_inv` | ~80 | Structural list inversion lemmas for ordered contexts. Domain-specific. |
| `and3`–`and5`, `or3`–`or4` + notations (446–476) | ~30 | N-ary conjunction/disjunction with SSReflect-style bracket notation. |
| Tactics: `break_match`, `invc`, `forward`, `eqapply` | ~50 | Standard Coq proof engineering. No exact stdlib equivalent. |

### 1.4. `map.v` — Stdlib and Community Package Overlap

This is the largest single opportunity for replacement.

**Coq stdlib alternative**: `Coq.FSets.FMapList` or `Coq.Structures.OrderedTypeEx` + `Coq.FSets.FMapAVL`.

| map.v Feature | Stdlib Alternative |
|---|---|
| `OrderedType` module type | `Coq.Structures.Orders.OrderedType` (or `OrderedTypeFull`) |
| `NatOrderedType` | `Coq.Structures.OrderedTypeEx.Nat_as_OT` |
| `SortedMap` (sorted association list) | `Coq.FSets.FMapList.Make` (exact same data structure) |
| `MAP` interface (get/set/rem/fresh/ext) | `Coq.FSets.FMapInterface.S` (covers get/set/rem; missing `fresh` and `ext`) |

**What the stdlib doesn't provide**: The `fresh` operation (generating a key not in the map) and the extensionality lemma (`ext`). These are genuinely needed by `stlc_state.v` and would still need custom proofs on top of the stdlib map.

**Community alternative**: `coq-stdpp`'s `gmap` provides `fresh` via the `Fresh` typeclass and extensionality via `map_eq`.

**The `lt_irrelevant` proof** (map.v lines 65–107): This 42-line proof of proof irrelevance for `le` on `nat` is standard but nontrivial. Coq 8.16+ provides `Nat.le_irrel` in `PeanoNat`, and `Eqdep_dec.UIP_nat` can derive this more concisely.

| Opportunity | Lines Saved | Dependency Required |
|---|---|---|
| Replace `SortedMap` with `FMapList` | ~450 | Coq stdlib (FSets) |
| Replace `OrderedType` with `Orders` | ~50 | Coq stdlib |
| Replace `NatOrderedType` with `Nat_as_OT` | ~60 | Coq stdlib |
| Use `Nat.le_irrel` for `lt_irrelevant` | ~40 | Coq 8.16+ |
| **Total** | **~600** | |

### 1.5. Tradeoff Analysis

| Approach | Pros | Cons |
|---|---|---|
| **Keep status quo** | Zero dependencies, self-contained, full control over API | Maintenance burden for well-known lemmas, potential for subtle bugs |
| **Use only Coq stdlib** | No external deps, removes ~200 lines from util.v + ~500 from map.v | FSets API is verbose and module-heavy; `fresh` still needs custom code |
| **Adopt coq-stdpp** | Most comprehensive replacement; covers maps, lists, Forall variants | Heavy dependency (~40k LoC); pervasive notations may conflict; learning curve |
| **Adopt coq-ext-lib** | Lighter than stdpp; good list lemmas | Less coverage than stdpp; still an external dep |

**Recommendation**: At minimum, adopt the Coq stdlib's `FSets` for `map.v` and replace the 10+ lemmas in `util.v` that now have exact stdlib equivalents. This removes ~700 lines with zero external dependencies. The remaining `util.v` content is genuinely novel and should stay.

---

## 2. Code Quality Findings

### 2.1. Strengths

- **Consistent architecture**: Every language follows the exact same operator → ABT → AST → isomorphism → abt_util pattern. This uniformity makes the codebase highly navigable.
- **Clean module structure**: Coq's module system is used effectively for namespace separation (e.g., `expr.t`, `type.t`, `step.t`, `value.t`).
- **Minimal axiom usage**: `Print Assumptions` is called after every major theorem, demonstrating axiom awareness.
- **Proof style**: Proofs are generally concise and well-structured, using `firstorder`, `intuition`, and custom tactics effectively.

### 2.2. Issues

#### 2.2.1. Bogus Default Values

Every `of_abt` function includes a catch-all case returning `var 0`:

```coq
(* stlc.v:74 *)
| _ => var 0 (* bogus *)
```

This is present in all 6 language files. While documented as "bogus" and unreachable for well-scoped terms, it means `of_abt` is not injective on the full domain, and pattern-matching exhaustiveness checking is defeated. A safer alternative would be to:
- Return `option t` and prove the isomorphism for the `Some` case, or
- Use a `ws`-indexed type to make the well-scoped invariant structural.

The current approach is pragmatic and works, but it is a recurring code smell across the project.

#### 2.2.2. Duplicated Code: ABT Module Type vs Implementation

`abt.v` contains the `ABT` module type (lines 25–413) and the `abt` module implementation (lines 415–1714). The type signatures in `ABT` are all declared as `Parameter` and then proved as `Lemma` in `abt`. This means every signature appears twice — once abstractly and once concretely. The `ABT` module type alone is ~390 lines, most of which is signature duplication.

This is a Coq module system limitation, but could be mitigated by:
- Using `Include` to generate the module type from the implementation, or
- Using typeclasses instead of modules for some of the abstraction.

#### 2.2.3. Redundant `_binders` Definitions

Throughout `abt.v`, each operation on `t` has a parallel `_binders` definition for `list binder`:

```coq
(* abt.v, repeated pattern *)
Definition ws_binders := fix go_list ...
Definition wf_binders := fix go_list ...
Definition t_map_binders := fix go_list ...
Definition shift_binders := fix go_list ...
Definition subst_binders := fix go_list ...
```

These are identical to the `let fix` blocks inside the corresponding `Fixpoint` definitions. They exist because Coq cannot directly refer to the inner `fix` by name. This is unavoidable with the current mutual recursion approach, but it does add ~50 lines of pure duplication.

#### 2.2.4. Inconsistent Module Naming

| File | Operator Module | AST Module | Basis Module |
|---|---|---|---|
| `stlc.v` | `exprop` | `expr_ast` | `expr_basis` |
| `f.v` | `exprop` / `tyop` | `expr_ast` / `type_ast` | `expr_basis` / `type_basis` |
| `linear.v` | `expr.op` | `expr.ast` | `expr.basis` |
| `f_combined.v` | `op` | `ast` | `basis` |

The linear calculus uses a nested module structure (`expr.op`, `expr.ast`) while STLC uses a flat naming convention (`exprop`, `expr_ast`). `f_combined.v` uses bare names. This inconsistency makes it harder to navigate across files.

**Recommendation**: Adopt the `linear.v` nested module style consistently.

#### 2.2.5. `eqapply` Tactic Scalability

The `eqapply` tactic (util.v:1002–1044) is a 42-line match cascade handling 1–4 argument functions:

```coq
Ltac eqapply H :=
  match type of H with
  | ?f ?X1 ?X2 ?X3 ?X4 => ...
  | ?f ?X1 ?X2 ?X3 => ...
  | ?f ?X1 ?X2 => ...
  | ?f ?X1 => ...
  end.
```

This is brittle and doesn't handle 5+ arguments. A more robust approach would use `congruence` or `f_equal` combinators.

---

## 3. Architecture Review

### 3.1. ABT-as-Isomorphism Design

The central design — proving that each language's AST is isomorphic to an ABT instantiation — is sound and effective. The `SYNTAX_BASIS` module type clearly specifies the contract, and the `abt_util` functor delivers on its promise of free substitution lemmas.

**One concern**: The isomorphism proof obligations are substantial. Each new language must provide:
- `to_abt`, `of_abt` (encoding/decoding)
- `of_to_abt`, `to_of_abt` (round-trip)
- `t_map_to_abt_comm`, `shift_to_abt_comm`, `subst_to_abt_comm` (commutation)
- `wf_to_abt` (well-formedness preservation)
- `map_shift_to_abt_comm` (mapped shift commutation)
- `identity_subst_to_abt_comm` (identity substitution)
- `var_to_abt` (variable encoding)

That's 10 proof obligations. The `basis_util` Ltac tactics handle most of these, but any non-standard operator (like `addr n` in `stlc_state.v`, which is parameterized by a nat) requires manual proof work.

### 3.2. Dual-ABT vs Single-ABT for System F

`f.v` uses separate ABTs for types and expressions. `f_combined.v` uses a single combined ABT. Both approaches work, but the dual-ABT approach is more principled because:
- Type substitution and term substitution are genuinely distinct operations.
- The combined approach allows ill-formed terms where type constructors appear in expression positions.
- The separated approach enforces the sort distinction structurally.

The existence of both in the codebase is valuable as a comparison, but for new languages, the separated approach should be preferred.

### 3.3. Operational Semantics: `step.star` Definition

Each language defines `star` (reflexive-transitive closure of the step relation) manually:

```coq
(* stlc.v pattern, repeated in f.v, linear.v, etc. *)
Inductive star : t -> t -> Prop :=
| refl : forall e, star e e
| step_l : forall e1 e2 e3, t e1 e2 -> star e2 e3 -> star e1 e3.
```

Coq's `Relations.Relation_Operators.clos_refl_trans` (or `clos_refl_trans_1n` for the left-recursive variant) provides this generically. However, the custom definition is left-recursive which matches the `step_l` / `star_trans` usage pattern in proofs, so the standard `clos_refl_trans` (which is right-recursive) would require proof restructuring. The custom `star` also enables domain-specific congruence lemmas (`star_app1`, `star_app2`, etc.) which are easier to state with the concrete type.

**Verdict**: Keeping the custom `star` is reasonable, but consider defining it once in `util.v` or a shared module rather than repeating it per-language.

---

## 4. Proof Engineering Review

### 4.1. Proof Robustness

Proofs generally use `destruct`, `induction`, `simpl`, `intuition`, and `firstorder` — all robust against minor definition changes. The `break_match` tactic is well-designed and used consistently.

**Fragility risk**: Several proofs use `cbn [V]` or `cbn [expr.subst]` to control reduction, which is sensitive to definition ordering. If `V` or `subst` changes structure, these proofs break.

### 4.2. Automation Opportunities

The `has_sem_type` proofs in `stlc_unary.v` follow a highly regular pattern:
1. Unfold `t`.
2. Split into `wf` and semantic parts.
3. Introduce the substitution environment.
4. Reduce.
5. Apply V_E or E_star.

A custom Ltac or Ltac2 tactic could automate 80%+ of these cases. The same pattern repeats in `f_unary.v`, `stlc_binary.v`, and `f_binary.v`.

### 4.3. Use of `lia`

The project uses `lia` effectively for arithmetic goals. No manual arithmetic proofs were found where `lia` would have sufficed — good.

### 4.4. Hint Database Management

```coq
(* util.v:7 *)
Global Hint Constructors Forall Forall2 : core.
```

Adding hints to the `core` database is generally discouraged in large projects because it can cause `auto` to slow down or produce unexpected results. For a project of this size it's fine, but as the codebase grows, creating a project-specific hint database (e.g., `mm_hints`) would be safer.

---

## 5. Duplication and Redundancy

### 5.1. Cross-File Duplication

| Pattern | Files | Lines per instance |
|---|---|---|
| `terminating` module definition | `stlc_unary.v`, `stlc_binary.v`, `f_unary.v`, `f_binary.v` | 8–12 |
| `V_value` lemma | `stlc_unary.v`, `stlc_binary.v`, `f_unary.v`, `f_binary.v` | 6–10 |
| `V_E` lemma | all 4 logical relation files | 4–6 |
| `V_closed` lemma | all 4 logical relation files | 4–6 |
| `V_list_closed` lemma | all 4 logical relation files | 6–10 |
| `E_step` / `E_step1` / `E_step2` | all 4 logical relation files | 6–10 |
| `E_star` / `E_star1` / `E_star2` | all 4 logical relation files | 6–8 |
| `star` definition + congruence lemmas | `stlc.v`, `f.v`, `f_combined.v`, `linear.v` | 20–40 |
| `value` inductive definition | `stlc.v`, `f.v`, `f_combined.v`, `stlc_state.v` | 5–10 |

**Total estimated duplication**: ~200–300 lines across the project.

The `terminating` module is a particularly clear case:

```coq
(* stlc_unary.v — unary version *)
Definition t (P : expr.t -> Prop) (e : expr.t) :=
  exists v, step.star e v /\ value.t v /\ P v.

(* stlc_binary.v — binary version *)
Definition t (P : expr.t -> expr.t -> Prop) (e1 e2 : expr.t) :=
  exists v1 v2, step.star e1 v1 /\ step.star e2 v2 /\
    value.t v1 /\ value.t v2 /\ P v1 v2.
```

These could be parameterized by a "term pair" structure or by arity, but the current duplication is manageable for 4 files.

### 5.2. Intra-File Duplication in abt.v

The most significant intra-file duplication is the ABT module type vs implementation (~390 lines of signature declarations that mirror the ~1300 lines of proofs). This is a Coq module system constraint, not a code quality issue.

---

## 6. Build and Project Organization

### 6.1. Flat Directory Structure

All 14 `.v` files live in the project root. For a project of this size, this is acceptable but borderline. If more languages or models are added, a directory structure like:

```
src/
  core/     — util.v, map.v, abt.v, abtutil.v
  stlc/     — stlc.v, stlc_unary.v, stlc_binary.v, stlc_state.v
  systemf/  — f.v, f_unary.v, f_binary.v, f_combined.v
  linear/   — linear.v, ordered_sequent.v
```

would improve navigability.

### 6.2. Build System

The Makefile is minimal and correct. One improvement: add a `make check` or `make validate` target that runs `coqchk` on the compiled files to verify proof consistency.

### 6.3. Missing CI

No CI configuration was found (no `.github/workflows/`, `.gitlab-ci.yml`, etc.). For a formal verification project, CI is particularly valuable to catch regressions. A simple GitHub Actions workflow running `make` on each push would provide significant value.

### 6.4. No `.gitignore`

There is no `.gitignore` to exclude `*.vo`, `*.vos`, `*.vok`, `*.glob`, `Makefile.coq`, `Makefile.coq.conf`, and `.coqdeps.d` files. These build artifacts should not be tracked.

---

## 7. Recommendations Summary

### High Priority (Low effort, high value)

| # | Recommendation | Effort | Impact |
|---|---|---|---|
| 1 | Replace `util.v` lemmas with Coq 8.13+ stdlib equivalents | 2h | -120 lines, reduced maintenance |
| 2 | Add `.gitignore` for Coq build artifacts | 5min | Cleanliness |
| 3 | Add CI (GitHub Actions with `make`) | 30min | Regression protection |

### Medium Priority (Moderate effort, good value)

| # | Recommendation | Effort | Impact |
|---|---|---|---|
| 4 | Replace `map.v` with `Coq.FSets.FMapList` + custom `fresh`/`ext` | 1d | -500 lines, use battle-tested code |
| 5 | Extract `star` definition to shared module | 1h | -60 lines of cross-file duplication |
| 6 | Standardize module naming (adopt `linear.v` nested style) | 2h | Consistency |
| 7 | Create project-specific hint database instead of extending `core` | 30min | Future-proofing |

### Low Priority (Higher effort or lower value)

| # | Recommendation | Effort | Impact |
|---|---|---|---|
| 8 | Abstract `terminating` / `V_value` / `E_step` into shared logical-relation infrastructure | 1d | -200 lines, DRYer logical relations |
| 9 | Make `of_abt` return `option t` for type safety | 2d | Eliminates bogus defaults, major refactor |
| 10 | Add `coqchk` validation target to Makefile | 15min | Stronger verification |
| 11 | Consider adopting `coq-stdpp` (if project grows significantly) | 1w | Would eliminate most of util.v |
| 12 | Organize into subdirectories | 2h | Better navigation at scale |

### Do Not Change

- The ABT framework design is sound and should be preserved.
- The dual-ABT approach for System F is correct and should remain.
- Custom `star` per-language (while duplicative) allows language-specific congruence lemmas.
- The `and3`/`and5`/`or3`/`or4` types with bracket notation are lightweight and useful — not worth removing.
- The `partial_zip` and `partial_fold_left` modules are domain-specific and well-implemented.
