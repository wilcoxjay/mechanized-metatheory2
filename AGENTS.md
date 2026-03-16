# Architectural Report: Mechanized Metatheory 2

## Executive Summary

This repository is a Coq formalization of programming language metatheory using logical relations. Its central architectural contribution is a **generic Abstract Binding Tree (ABT) framework** that factors out the boilerplate of de Bruijn variable binding, shifting, and capture-avoiding substitution into a single reusable library. Client languages (STLC, System F, linear lambda calculus, etc.) obtain substitution lemmas essentially for free by proving a syntactic isomorphism between their concrete AST and the generic ABT representation.

The codebase formalizes five distinct languages and six logical relation models across approximately 12,100 lines of Coq, all sharing the same binding infrastructure.

---

## Table of Contents

1. [Repository Layout](#repository-layout)
2. [Build System](#build-system)
3. [Core Infrastructure Layer](#core-infrastructure-layer)
4. [ABT Framework Architecture](#abt-framework-architecture)
5. [Language Formalizations](#language-formalizations)
6. [Logical Relations Architecture](#logical-relations-architecture)
7. [Module Dependency Graph](#module-dependency-graph)
8. [Design Patterns and Idioms](#design-patterns-and-idioms)
9. [Proof Engineering Techniques](#proof-engineering-techniques)
10. [Extension Points and Future Work](#extension-points-and-future-work)
11. [Agent Guidelines](#agent-guidelines)

---

## Repository Layout

The project uses a flat directory structure with all Coq source files at the root. Files are logically organized into four tiers:

```
mechanized-metatheory2/
├── _CoqProject          # Coq build configuration (namespace: mm)
├── Makefile              # Build wrapper using coq_makefile
├── README.md             # Project overview and file guide
├── TODO.md               # Planned extensions
│
├── util.v                # [1044 lines] Standard library extensions
├── map.v                 # [738 lines]  Abstract ordered map interface
│
├── abt.v                 # [1714 lines] Core ABT framework
├── abtutil.v             # [803 lines]  ABT-to-AST isomorphism utilities
│
├── stlc.v                # [694 lines]  Simply Typed Lambda Calculus
├── stlc_unary.v          # [240 lines]  STLC unary logical relation
├── stlc_binary.v         # [455 lines]  STLC binary logical relation
├── stlc_state.v          # [552 lines]  STLC with mutable references
│
├── f.v                   # [1031 lines] System F (polymorphic lambda calculus)
├── f_unary.v             # [869 lines]  System F unary logical relation
├── f_binary.v            # [1027 lines] System F binary logical relation
├── f_combined.v          # [1021 lines] System F with combined syntax
│
├── ordered_sequent.v     # [288 lines]  Cut-free ordered sequent calculus
└── linear.v              # [1641 lines] Linear lambda calculus
```

All modules are in the Coq namespace `mm` (set by `-Q . mm` in `_CoqProject`).

---

## Build System

The build is straightforward:

- **`_CoqProject`**: Declares the module namespace (`-Q . mm`) and lists files in compilation order. The order matters: foundational modules (util, map, abt, abtutil) precede language-specific files.
- **`Makefile`**: A thin wrapper that generates `Makefile.coq` from `_CoqProject` using `coq_makefile`, then delegates to it. Supports `make all` and `make clean`.

To build: run `make` from the project root.

Dependencies: Coq standard library only (`List`, `Arith`, `Lia`, `Relations`). No external packages (e.g., no Coq-Equations, no MetaCoq).

---

## Core Infrastructure Layer

### util.v (1,044 lines)

A "prelude" module extending Coq's standard library with lemmas and tactics used throughout the project:

- **`Forall` / `Forall2` / `Forall3` extensions**: Lemmas for pointwise list predicates, including nth-error accessors (`Forall2_nth_error1`, `Forall2_nth_error2`), construction from nth (`Forall_from_nth`), and a custom `Forall3` predicate for ternary relations over three lists (used in binary logical relations).
- **List manipulation**: `nth_error_map`, `nth_error_app`, `firstn_app`, `skipn_app`, and many others providing fine-grained control over list decomposition.
- **Decidability**: Instances and lemmas for decidable equality on `nat` and lists.
- **Tactics**: `break_match` (case-split on match expressions), `invc` (inversion + clear), and `forward` (forward reasoning via modus ponens on hypotheses).

### map.v (738 lines)

An abstract map interface used by `stlc_state.v` for modeling heap memory:

- Defines `ordered_type` module type (types with decidable linear order).
- Provides `natorder` (ordered type on `nat`).
- Implements finite maps as association lists with ordered keys.
- Supports `lookup`, `insert`, `dom` (domain as sorted list), and freshness (`fresh` key generation).

---

## ABT Framework Architecture

The ABT framework (`abt.v` + `abtutil.v`) is the architectural centerpiece. It eliminates the need to re-prove substitution lemmas for each language.

### abt.v (1,714 lines) — Core ABT Module

#### Data Model

The framework is parametrized by an `OPERATOR` module type:

```coq
Module Type OPERATOR.
  Parameter t : Type.                              (* operator type *)
  Parameter eq_dec : forall x y : t, {x = y} + {x <> y}.  (* decidable equality *)
  Parameter arity : t -> arity.t.                  (* arity = list of valences *)
End OPERATOR.
```

A **valence** is a natural number indicating how many variables an operator binds in a given argument position. An **arity** is a list of valences. For example:
- `abs` (lambda abstraction) has arity `[1]` — one argument that binds 1 variable.
- `app` (application) has arity `[0; 0]` — two arguments, each binding 0 variables.
- `If` has arity `[0; 0; 0]` — three non-binding arguments.

The ABT type itself is mutually inductive:

```coq
Inductive t :=
| var (x : nat) : t           (* de Bruijn variable *)
| op : O.t -> list binder -> t  (* operator applied to binders *)
with binder :=
| bind (v : valence.t) : t -> binder.  (* binds v variables over a body *)
```

#### Key Operations

1. **Well-scopedness (`ws`)**: Checks that the number of binders and their valences match the operator's arity. This is a structural well-formedness check, not a scoping check.

2. **Well-formedness (`wf n`)**: Checks that all variable indices are less than `n` (i.e., all variables are bound within scope `n`). Under a binder of valence `v`, the bound increases by `v`.

3. **`t_map`**: Generic traversal function that applies a transformation to variables, threading a "cutoff" counter through binders. This is the basis for both shifting and substitution.

4. **Shifting (`shift c d`)**: Increments all free variables (those with index >= `c`) by `d`. Used to adjust de Bruijn indices when moving terms under binders.

5. **Substitution (`subst rho`)**: Replaces variable `i` with the `i`-th element of `rho`, shifting as needed to avoid capture. The substitution list `rho` acts as a simultaneous substitution.

6. **Identity substitution (`identity_subst n`)**: Produces `[var 0; var 1; ...; var (n-1)]`, which acts as a no-op when applied.

7. **`descend n rho`**: Extends a substitution under `n` binders by prepending identity entries and shifting existing entries. This is the key operation that makes capture-avoiding substitution work.

#### Key Theorems Proved Once-and-for-All

- `shift_shift`: Composition of shifts.
- `shift_subst`, `subst_shift`: Interaction between shifting and substitution.
- `subst_subst`: Composition of substitutions.
- `identity_subst_subst_id`: Identity substitution is a no-op.
- `wf_shift`, `wf_subst`: Well-formedness is preserved by shifting and substitution.
- Various `wf_identity_subst`, `wf_descend` lemmas.

These theorems are proved once at the ABT level and then transferred to every client language via the isomorphism bridge.

### abtutil.v (803 lines) — Client Interface

Defines the `SYNTAX_BASIS` module type that clients must implement:

```coq
Module Type SYNTAX_BASIS.
  Declare Module A : ABT.
  Parameter t : Type.                    (* client AST type *)
  Parameter var : nat -> t.              (* variable constructor *)
  Parameter to_abt : t -> A.t.          (* encoding into ABT *)
  Parameter of_abt : A.t -> t.          (* decoding from ABT *)

  (* Isomorphism laws *)
  Parameter of_to_abt : forall e, of_abt (to_abt e) = e.
  Parameter to_of_abt : forall a, A.ws a -> to_abt (of_abt a) = a.

  (* Commutation with operations *)
  Parameter shift_to_abt_comm : ...
  Parameter subst_to_abt_comm : ...
  Parameter wf_to_abt : ...
  ...
End SYNTAX_BASIS.
```

The functor `abt_util(SB : SYNTAX_BASIS)` then provides:
- `descend` for the client type.
- `wf_shift`, `wf_subst`, and other lemmas lifted from the ABT level.
- `shift_subst`, `subst_shift`, `subst_subst` for the client type.
- `identity_subst` properties.

This architecture means each new language only needs to:
1. Define its operators and arities.
2. Define concrete AST and the `to_abt`/`of_abt` isomorphism.
3. Define client-level `shift`, `subst`, `wf`, etc., and prove they commute with the ABT versions.

The `abtutil.v` module also provides Ltac tactics to automate parts of the isomorphism proofs.

---

## Language Formalizations

### Simply Typed Lambda Calculus (stlc.v, 694 lines)

**Types**: `bool`, `arrow ty1 ty2`

**Expressions** (5 operators): `abs` (lambda, valence [1]), `app` (application, valence [0;0]), `tt`, `ff` (boolean literals, valence []), `If` (conditional, valence [0;0;0]).

**Structure**:
- `exprop` module: Operator definitions with arities.
- `expr_abt`: ABT instantiation via `abt.abt exprop`.
- `expr_ast`: Concrete inductive AST type.
- `expr_basis`: `SYNTAX_BASIS` implementation with `to_abt`/`of_abt` functions.
- `expr`: The full `abt_util` instantiation providing `shift`, `subst`, `wf`, and all associated lemmas.
- `value` module: Inductive definition of values (abstractions and boolean literals).
- `step` module: Small-step call-by-value operational semantics with `star` (reflexive-transitive closure).
- `has_type` module: Typing judgment `Gamma |- e : ty` using list-based contexts (de Bruijn indexed).

### System F (f.v, 1,031 lines)

Extends STLC with polymorphism. Notably uses **two separate ABT instantiations** — one for types and one for expressions:

**Type operators** (`tyop`): `arrow`, `all`, `exist`, `bool` — types can contain bound type variables.

**Expression operators** (`exprop`): `abs`, `app`, `tyabs`, `tyapp`, `pack`, `unpack`, `tt`, `ff`, `If`.

This dual-ABT approach means types and expressions have independent substitution mechanisms, which is essential since type variables and term variables occupy separate namespaces. The typing judgment tracks both a type variable count and a term variable context.

### System F Combined (f_combined.v, 1,021 lines)

An alternative System F formalization using a **single combined syntactic category** where types and expressions share one ABT. Operators include both type constructors (`arrow`, `all`, `bool`) and expression forms (`abs`, `app`, `tyabs`, `tyapp`, `tt`, `ff`, `If`). No existential types.

This design trades separation of concerns for a unified substitution mechanism. It demonstrates the flexibility of the ABT framework — the same infrastructure supports both the separated and unified approaches.

### STLC with State (stlc_state.v, 552 lines)

Extends STLC with mutable references:

**Additional operators**: `ref` (allocation), `deref` (read), `assign` (write), `addr n` (heap address literal, parametrized by address `n`).

**Additional type**: `ref ty` (reference to `ty`).

**Key differences from pure STLC**:
- Operational semantics is a relation over `(heap, expr)` pairs, not just expressions.
- The heap is modeled using the `map` module as a finite map from `nat` to expressions.
- Stepping produces a new heap alongside the resulting expression.
- Uses the `map.v` infrastructure for fresh address generation and heap operations.

### Linear Lambda Calculus (linear.v, 1,641 lines)

A substructural type system enforcing linearity:

**Types**: `lolli` (linear implication), `tensor` (multiplicative conjunction), `ichoose`/`uchoose` (additive conjunction/disjunction), `one` (unit).

**Expressions** (12 operators): `abs`, `app`, `both`, `let_pair`, `oneof`, `fst`, `snd`, `inl`, `inr`, `case`, `tt`, `let_tt`.

The typing judgment splits contexts linearly — each variable must be used exactly once. Context splitting is managed through explicit `Forall3` relations over contexts.

### Ordered Sequent Calculus (ordered_sequent.v, 288 lines)

A proof-theoretic formalization distinct from the lambda calculus family:

**Propositions**: `under` (ordered implication), `one` (unit). Several connectives are commented out (`over`, `fuse`, `twist`, `ichoose`, `uchoose`).

**Proof terms**: `var`, `tt`, `lettt`, `underabs`, `underapp`.

**Key result**: Cut admissibility (`cut_admissible'`), proved by strong induction on formula size + proof term sizes. The proof constructs an explicit cut-free proof term witnessing the admissibility.

This module does not use the ABT framework — it handles binding directly since ordered logic requires careful treatment of context ordering.

---

## Logical Relations Architecture

The project implements three families of logical relations:

### Unary Logical Relations (termination)

**Pattern** (from `stlc_unary.v`):

```coq
(* Termination predicate *)
Definition terminating P e := exists v, star e v /\ value v /\ P v.

(* Value relation: maps types to predicates on values *)
Fixpoint V ty e := match ty with
  | bool   => e = tt \/ e = ff
  | arrow  => wf 0 e /\ exists body, e = abs body /\
               forall e2, V ty1 e2 -> terminating (V ty2) (subst [e2] body)
end.

(* Expression relation: termination into the value relation *)
Notation E ty := (terminating (V ty)).
```

**Key lemmas proved**: `V_value` (values in V are syntactic values), `V_closed` (values in V are closed), `V_E` (V implies E), `E_step` (backward closure under stepping).

**Fundamental theorem**: If `has_type Gamma e ty` and the environment satisfies the logical relation, then `E ty (subst env e)`.

### Unary Logical Relations for System F (f_unary.v)

Extends the pattern with **candidate relations** for polymorphic types:

```coq
Definition candidate := expr.t -> Prop.
Definition candidate_wf S := forall e, S e -> value e /\ wf 0 e.

Fixpoint V ty (d : list candidate) e := match ty with
  | var alpha  => nth_error d alpha  (* look up candidate *)
  | all ty'    => wf 0 e /\ exists body, e = tyabs body /\
                   forall S, candidate_wf S -> terminating (V ty' (S :: d)) body
  | exist ty'  => wf 0 e /\ exists v, value v /\ e = pack v /\
                   exists S, candidate_wf S /\ V ty' (S :: d) v
  | ...
end.
```

Candidates interpret type variables: when we encounter `forall alpha. ty`, we quantify over all well-formed candidates. This is the standard Girard-style reducibility candidates approach.

**Free theorems**: `f_unary.v` includes applications demonstrating that the logical relation implies parametricity results (e.g., the only inhabitants of `forall X. X -> X` are the identity).

### Binary Logical Relations (contextual equivalence)

**Pattern** (from `stlc_binary.v`):

```coq
Definition terminating P e1 e2 :=
  exists v1 v2, star e1 v1 /\ star e2 v2 /\
    value v1 /\ value v2 /\ P v1 v2.

Fixpoint V ty e1 e2 := match ty with
  | bool   => (e1 = tt /\ e2 = tt) \/ (e1 = ff /\ e2 = ff)
  | arrow  => wf 0 e1 /\ wf 0 e2 /\
               exists body1 body2, e1 = abs body1 /\ e2 = abs body2 /\
               forall v1 v2, V ty1 v1 v2 ->
                 terminating (V ty2) (subst [v1] body1) (subst [v2] body2)
end.
```

Binary relations relate *pairs* of expressions, establishing that they are contextually equivalent. The System F binary variant (`f_binary.v`) uses paired candidates.

---

## Module Dependency Graph

```
                    Coq Standard Library
                           │
                     ┌─────┴─────┐
                     │           │
                  util.v      map.v
                     │           │
              ┌──────┴──────┐    │
              │             │    │
           abt.v         (direct use by stlc_state.v)
              │
          abtutil.v
              │
     ┌────────┼─────────────────┬──────────────┐
     │        │                 │              │
   stlc.v   f.v          f_combined.v     linear.v
     │        │
  ┌──┼──┐   ┌─┼──┐
  │  │  │   │ │  │
  │  │  │   │ │  f_binary.v
  │  │  │   │ │
  │  │  │   │ f_unary.v
  │  │  │   │
  │  │  stlc_state.v (also depends on map.v)
  │  │
  │  stlc_binary.v
  │
  stlc_unary.v

  ordered_sequent.v ← depends only on util.v
```

---

## Design Patterns and Idioms

### 1. The Operator-Arity-ABT Pattern

Every language follows the same structure:
1. Define an `OPERATOR` module with operators and arities.
2. Instantiate `abt.abt` to get a raw ABT module.
3. Define a concrete AST as an inductive type.
4. Implement `SYNTAX_BASIS` (the `to_abt`/`of_abt` isomorphism).
5. Apply `abt_util` to get the full client interface.

### 2. Layered Module System

Each language uses Coq's module system to create clean namespace separation:
- `exprop` / `tyop`: Operator definitions.
- `expr_abt` / `type_abt`: Raw ABT instantiations.
- `expr_ast` / `type_ast`: Concrete syntax.
- `expr_basis` / `type_basis`: Isomorphism bridge.
- `expr` / `type`: Full client module with all operations and lemmas.
- `value`: Value predicate.
- `step`: Operational semantics.
- `has_type`: Typing judgment.

### 3. De Bruijn Indexing Throughout

Variables are represented as natural numbers (de Bruijn indices). Contexts are lists where position corresponds to the variable index. This eliminates alpha-equivalence issues but requires careful index management, which the ABT framework handles.

### 4. Separate Value and Expression Relations

Logical relations consistently distinguish:
- **V** (value relation): Defined by recursion on types, characterizes values.
- **E** (expression relation): Defined as `terminating(V ty)`, characterizes expressions that evaluate to values in V.

This separation is essential for well-foundedness of the definitions.

---

## Proof Engineering Techniques

### Custom Induction Principles

`abt.v` defines custom `rect` and `rect'` induction principles because Coq cannot automatically generate correct induction principles for the mutually inductive `t`/`binder` type with `list binder` arguments.

### Automation Tactics

- `break_match`: Destructs match expressions in goals and hypotheses.
- `invc`: Combines `inversion` with `clear` and `subst` for cleaner proof states.
- `forward`: Forward-chains on hypotheses to instantiate universals.
- Language-specific Ltac in `abtutil.v` for proving isomorphism obligations.

### Proof Transfer via Isomorphism

The central proof engineering technique: prove a property at the ABT level, then transfer it to the client AST via the commutation lemmas (e.g., `shift_to_abt_comm`, `subst_to_abt_comm`). This is done systematically in `abt_util` for all standard substitution lemmas.

### Well-Formedness Guards

Many lemmas carry `wf n e` hypotheses ensuring terms have variables within scope. The ABT framework provides `wf_shift` and `wf_subst` to propagate these through operations, and client languages inherit these automatically.

---

## Extension Points and Future Work

From `TODO.md` and the code structure, natural extensions include:

1. **New languages**: Follow the operator-arity-ABT pattern. Define operators, arities, AST, isomorphism, then the ABT framework provides substitution infrastructure.

2. **Step-indexed models**: Replace the termination-based logical relations with step-indexed versions to handle non-terminating languages (recursive types, general references).

3. **State and effects**: `stlc_state.v` demonstrates the pattern for heap-based semantics. Further work includes first-class continuations, exceptions, or concurrency.

4. **Substructural logic metatheory**: The `linear.v` and `ordered_sequent.v` modules lay groundwork for formalizing metatheorems from substructural logic (e.g., cut elimination for linear and ordered logics).

5. **Telescope representations**: Two approaches are noted — cons-list based and ABT-internal — for formalizing dependent contexts.

6. **Array equivalence**: Proving that functional arrays and heap-allocated arrays are equivalent for linearly-typed programs, via simulation or reasoning principle soundness.

---

## Agent Guidelines

### For AI agents working on this codebase:

**Building the project:**
```
make
```

**Understanding the architecture:**
- Start with `abt.v` and `abtutil.v` to understand the binding infrastructure.
- Read `stlc.v` as the simplest complete language formalization.
- Read `stlc_unary.v` as the simplest logical relation.

**Adding a new language:**
1. Create a new `.v` file importing `util`, `abt`, `abtutil`.
2. Define an operator module implementing `OPERATOR` (operators + arities).
3. Instantiate `abt.abt` with your operators.
4. Define a concrete AST inductive type.
5. Implement `SYNTAX_BASIS`: write `to_abt`/`of_abt` and prove the isomorphism.
6. Apply `abt_util` to get substitution lemmas for free.
7. Define `value`, `step`, and `has_type` modules.
8. Add the file to `_CoqProject` in the correct dependency order.

**Adding a new logical relation:**
1. Create a new `.v` file importing `util` and the target language module.
2. Define a `terminating` predicate (unary or binary).
3. Define the value relation `V` by recursion on types.
4. Define the expression relation `E` as `terminating(V ty)`.
5. Prove `V_value`, `V_closed`, `V_E`, and `E_step` lemmas.
6. Prove the fundamental theorem by induction on typing derivations.

**Common pitfalls:**
- The `of_abt` function must handle all non-well-scoped ABT terms (the `| _ => var 0 (* bogus *)` catch-all). Do not remove this case.
- De Bruijn indices shift under binders. When defining `t_map`, increment the cutoff by the binder's valence.
- The `_CoqProject` file order matters — files must be listed after their dependencies.
- The `ws` predicate checks structural well-scopedness (arity matching), while `wf` checks variable scoping. They are independent properties.

**Code style conventions:**
- Modules use short, lowercase names (`expr`, `type`, `step`, `value`).
- Operator modules use the suffix `op` (e.g., `exprop`, `tyop`).
- ABT-related modules follow the naming pattern: `*_abt`, `*_ast`, `*_basis`.
- Proofs use a mix of tactic-based and term-mode proof where appropriate.
- Ltac automation is used sparingly and defined locally in `util.v`.

**Testing changes:**
- Run `make` to check that all files compile. There are no separate test files — compilation is the test.
- If modifying `abt.v` or `abtutil.v`, all downstream files will recompile. Expect longer build times.
- If modifying `util.v`, nearly everything recompiles.
