# Final Project Reflections: Formal Verification of Church Encodings in Lean 4

## What was accomplished:

In this project I formalized and machine-verified a core library of
universe-polymorphic Church-encoded algebraic data types in Lean 4.

- Universe-Polymorphic: First I defined universe-polymorphic Church encodings alongside round-trip conversion bridges with `church` and `unchurch` so I could go from the impredicative/higher-rank encodings to Lean's native inductive types.

- Booleans (`CBool`): I implemented constructors `true` and `false`, the standard logical combinators like `not`, `and`, `or`, `xor`, `ifthen`, and verified beta-reduction rules, round-trip adequacy, and boolean algebra identities.

- Natural Numbers (`CNat`): I implemented constructors `zero`, `succ`, `one`, `isZero`, and both direct and higher-order iterative definitions of `add`, `mul`, and `exp`. Then I proved full arithmetic homomorphisms `church_add`, `church_mul`, `church_exp`, equivalence between direct and iterative implementations, and algebraic properties such commutativity and associativity. I also got started on implementing `pred` and `sub`.

- Option Types (`COption`): I implemented `none`, `some`, `isNone`, `isSome`, `getD`, `map`, and then verified eliminator rules and native `Option` homomorphisms.

- Product Types (`CPair`): I implemented `pair`, `fst`, `snd`, `swap`, `map`, `curry`/`uncurry`, proved definitional identities, swap involutivity, as well as currying/uncurrying.

- Sum Types (`CSum`): I implemented `inl`, `inr`, `elim`, predicates `isLeft`/`isRight`, `swap`, and `bimap`/`mapLeft`/`mapRight`, and then verified eliminator rules, round-trip adequacy, swap involutivity, and definitional laws.

- List Types (`CList`): I implemented `nil`, `cons`, `singleton`, `foldr`, `append`, `map`, `filter`, `isEmpty`, `head`, and `tail`. I then proved round-trip adequacy, encoding/decoding homomorphisms such as `church_append`, `church_map`, `church_filter`, and `church_tail`, as well as monoid and functor laws.

## What was not accomplished:

- Additional List Operations: I wasn't able to add more list operations like `length` and `reverse` as well as their homomorphisms. 

- More `CNat` Operations: I wanted to add comparison predicates like `le` and `eq`, division/modulo, as well as adding support signed integers. 

## Difficulties that I encountered:

- Because I designed the Church types as quantifiers over motives, any operation that eliminated a Church value into another Church value like `CNat.add'` or `CNat.exp'`, forced the eliminated input to live one universe higher. And keeping track of these different universe annotations was kind of a pain. 

- Because I designed the Church types in way where they always would begin with an implicit type binder like `∀ {α : Type u}`, Lean would frequently wrap expressions in invisible `fun {β} ↦ ...` lambdas which would then make tactics like `rw` fail. This made it so I had to use some janky workarounds like annotating with explicit universe applications (`@op.{u}`) or using other tactics like `change` or `funext`.

## Lessons learned:

### If I were to start this project afresh:

- I don't regret implementing the Church types the way I did, but I think that if I thought more about what using universal quantifiers would mean down the road would have made proving a lot of the theorems a lot smoother. 

- If I established a uniform proof style/template eariler on, I think I could have avoided a lot of the janky proof techniques I had to use. 

### If I had more time:

- Complete `CList`: Add `CList.length` and `CList.reverse` and any other functions that could think of.

- Formalize `CNat.pred` using `CPair`: By implementing Kleene's stepping-pair predecessor I could have a lambda calculus expression for `sub` that doesn't require any universe bumping.

- In hindsight, I think as a sort of conclusion I wish I came up with a practical example/use case of this library that could have showcased what these Church encodings can prove/show