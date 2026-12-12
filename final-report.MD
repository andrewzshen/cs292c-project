================================================================================
PROJECT REFLECTION: FORMAL VERIFICATION OF CHURCH ENCODINGS IN LEAN 4
================================================================================

1. WHAT WAS ACCOMPLISHED
--------------------------------------------------------------------------------
This project successfully formalized and machine-verified a core library of
universe-polymorphic Church-encoded algebraic data types in Lean 4 with zero
unproven obligations (`sorry`-free):

- Universe-Polymorphic Foundations:
  Defined universe-polymorphic Church encodings (parameterized over `.{u}`)
  alongside round-trip conversion bridges (`church` and `unchurch`) connecting
  impredicative/higher-rank encodings to Lean's native inductive types.

- Booleans (`CBool`):
  Implemented constructors (`true`, `false`), logical combinators (`not`, `and`,
  `or`, `xor`, `ite`), and verified beta-reduction rules, round-trip adequacy,
  and boolean algebra identities.

- Natural Numbers (`CNat`):
  Implemented constructors (`zero`, `succ`, `one`), predicates (`isZero`), and
  both direct continuation-passing arithmetic (`add`, `mul`, `exp`) and
  higher-order iterative definitions (`add'`, `mul'`, `exp'`). Proved full
  arithmetic homomorphisms (`church_add`, `church_mul`, `church_exp`),
  equivalence between direct and iterative implementations (`add_eq_add'`,
  `mul_eq_mul'`, `exp_eq_exp'`), and algebraic properties (commutativity and
  associativity).

- Option Types (`COption`):
  Implemented `none`, `some`, predicates (`isNone`, `isSome`), `getD`, `map`,
  and universe-shifted `bind`, verifying eliminator beta rules, native `Option`
  homomorphisms, and functor/monad laws on canonical values.

- Product Types (`CPair`):
  Implemented `pair`, projections (`fst`, `snd`), `swap`, bifunctor `map`, and
  `curry`/`uncurry`, proving definitional beta/eta identities, swap involutivity,
  and the curry/uncurry adjunction.

- List Types (`CList`):
  Implemented `nil`, `cons`, `singleton`, `foldr`, `append`, `map`, `filter`,
  `isEmpty`, `head`, and paramorphic `tail`. Proved round-trip adequacy,
  encoding/decoding homomorphisms (`church_append`, `church_map`,
  `church_filter`, `church_tail`), monoid laws, and definitional functor laws.


2. WHAT WAS NOT ACCOMPLISHED
--------------------------------------------------------------------------------
While the core algebraic data structures and their primary operations were
fully verified, several planned extensions remained out of scope due to time
constraints:

- Additional List Operations:
  `length` and `reverse` (along with their homomorphisms to `List.length` and
  `List.reverse`, and involution `reverse (reverse xs) = xs`) were deferred.

- Sum Types (`CSum` / Either):
  Church-encoded disjoint unions (`inl`, `inr`, `elim`, `mapLeft`, `mapRight`,
  and `swap`) were planned as the dual to `CPair` but not yet implemented.

- Universal Eta-Uniqueness for Arbitrary Terms:
  Most algebraic laws (such as `add_comm` or `append_nil_right`) were proven
  for canonical terms in the image of `church` (e.g., `church m`, `church xs`)
  rather than arbitrary inhabitants of `CNat.{u}` or `CList.{u}`, which in
  dependent type theory require parametricity (Reynolds' abstraction theorem)
  to rule out exotic terms.

- Predecessor and Subtraction on `CNat`:
  Kleene's pair-based `pred` and truncated subtraction (`sub`) on `CNat` were
  not formalized.


3. DIFFICULTIES ENCOUNTERED
--------------------------------------------------------------------------------
Several subtle interactions between Church encodings and Lean 4's elaborator
and kernel created significant friction during proof engineering:

- Universe Level Bumping (`Type u` vs. `Type (u + 1)`):
  Because a Church-encoded type `T : Type (u + 1)` quantifies over motives
  `{β : Type u}`, any operation that eliminates a Church value into another
  Church value—such as `CNat.add'`, `CNat.exp'`, or `COption.bind`—forces the
  eliminated input to live one universe higher (`CNat.{u + 1}`,
  `COption.{u + 1}`). Keeping track of universe annotations across nested
  applications required careful management.

- Implicit Lambda Insertion and Higher-Rank Equality:
  Because Church types begin with an implicit type binder (`∀ {α : Type u}` or
  `∀ {β : Type u}`), Lean frequently wrapped expressions in invisible
  `fun {β} ↦ ...` lambdas. Standard `rw` tactics often failed to match
  syntactic patterns unless definitions were annotated with explicit universe
  applications (`@op.{u}`) and normalized with `change` or peeled apart with
  `funext β ...` and nested `congrFun` calls.

- Reducer Control in `simp` vs. Definitional Reduction:
  In proofs like `church_filter` and `add_eq_add'`, overly broad `simp` calls
  either left intermediate definitions unreduced or unfolded matches into
  `if ... then ... else ...` expressions inside lambdas where hypotheses could
  no longer rewrite them. Balancing `dsimp only`, `simp only`, `change`, and
  `rfl` required deliberate tactic discipline.

- Paramorphic Recursion (`CList.tail`):
  Unlike structural folds (`map`, `append`), `tail` requires encoding a
  paramorphism via higher-order continuation passing. Proving `tail_cons`
  revealed that standard induction fixed the outer head element too early,
  requiring `induction t generalizing h` so the inductive hypothesis applied
  to the inner head.


4. LESSONS LEARNED: STARTING AFRESH & FUTURE EXTENSIONS
--------------------------------------------------------------------------------
If starting this project afresh:

- Standardize Tactic Patterns Early:
  Establish a uniform proof template from day one—explicit `@op.{u}` signatures
  in theorem statements, `funext` + `dsimp only` for functional equalities, and
  `simp only` with explicit lemma lists—rather than discovering elaborator
  quirks ad hoc per module.

- Prefer Continuation-Composition Over Constructor-Building:
  Defining combinators like `CPair.map` and `CList.map` by composing directly
  with the outer continuation (`fun f => p (fun a b => f (g a) (h b))`) avoids
  universe bumps and makes functor laws (`map_id`, `map_comp`) hold
  definitionally by `rfl` for all inhabitants, not just `church`-encoded ones.

- Introduce `let`-Free Theorem Statements Consistently:
  Avoid local `let` bindings inside theorem signatures so every proven
  homomorphism immediately doubles as a clean rewrite rule (`rw [← church_*]`)
  for downstream algebraic proofs.

If extending the project with more time:

- Complete `CList` and `CSum`:
  Add `CList.length` and `CList.reverse` (using a difference-list / CPS
  accumulator to keep it universe-preserving), then implement `CSum` to
  complete the standard polynomial type constructors (`0`, `1`, `+`, `×`, `List`).

- Formalize `CNat.pred` via `CPair`:
  Connect `Pair.lean` and `Nat.lean` by implementing Kleene's stepping-pair
  predecessor (`pred`) and verifying `unchurch (pred (church n)) = n - 1`.

- Explore Relational Parametricity:
  Formalize internal parametricity relations for `CBool`, `CNat`, and `CList`
  to prove that every inhabitant of a Church type is extensionally equal to
  `church (unchurch x)`, upgrading canonical-input theorems to full universal
  eta-laws.
================================================================================