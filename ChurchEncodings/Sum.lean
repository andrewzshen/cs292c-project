import ChurchEncodings.Bool

namespace Church

universe u

def CSum (α : Type u) (β : Type u) : Type (u + 1) :=
  ∀ {γ : Type u}, (α → γ) → (β → γ) → γ

namespace CSum

-- Functionality
def inl {α β : Type u} (a : α) : CSum.{u} α β :=
  fun f _ => f a

def inr {α β : Type u} (b : β) : CSum.{u} α β :=
  fun _ g => g b

def elim {α β γ : Type u} (f : α → γ) (g : β → γ) (s : CSum.{u} α β) : γ :=
  s f g

def isLeft {α β : Type u} (s : CSum.{u} α β) : CBool.{u} :=
  s (fun _ => CBool.true) (fun _ => CBool.false)

def isRight {α β : Type u} (s : CSum.{u} α β) : CBool.{u} :=
  s (fun _ => CBool.false) (fun _ => CBool.true)

def swap {α β : Type u} (s : CSum.{u} α β) : CSum.{u} β α :=
  fun f g => s g f

def bimap {α β α' β' : Type u} (f : α → α') (g : β → β') (s : CSum.{u} α β) : CSum.{u} α' β' :=
  fun l r => s (fun a => l (f a)) (fun b => r (g b))

def mapLeft {α β α' : Type u} (f : α → α') (s : CSum.{u} α β) : CSum.{u} α' β :=
  bimap f id s

def mapRight {α β β' : Type u} (g : β → β') (s : CSum.{u} α β) : CSum.{u} α β' :=
  bimap id g s

def church {α β : Type u} (s : Sum α β) : CSum.{u} α β :=
  match s with
  | Sum.inl a => inl a
  | Sum.inr b => inr b

def unchurch {α β : Type u} (s : CSum.{u} α β) : Sum α β :=
  s Sum.inl Sum.inr

-- Sanity checks
example : unchurch (inl 10 : CSum.{0} Nat Bool) = Sum.inl 10 := rfl
example : unchurch (inr true : CSum.{0} Nat Bool) = Sum.inr true := rfl

example : elim (· + 1) (fun b => if b then 100 else 0) (inl 41 : CSum.{0} Nat Bool) = 42 := rfl
example : CBool.unchurch (isLeft (inl 10 : CSum.{0} Nat Bool)) = true := rfl
example : CBool.unchurch (isRight (inr true : CSum.{0} Nat Bool)) = true := rfl
example : unchurch (swap (inl 10 : CSum.{0} Nat Bool)) = Sum.inr 10 := rfl

-- Eliminator beta rules
@[simp]
theorem elim_inl {α β γ : Type u} (f : α → γ) (g : β → γ) (a : α) :
  @elim.{u} α β γ f g (@inl.{u} α β a) = f a
:= rfl

@[simp]
theorem elim_inr {α β γ : Type u} (f : α → γ) (g : β → γ) (b : β) :
  @elim.{u} α β γ f g (@inr.{u} α β b) = g b
:= rfl

@[simp]
theorem unchurch_inl {α β : Type u} (a : α) :
  unchurch (@inl.{u} α β a) = Sum.inl a
:= rfl

@[simp]
theorem unchurch_inr {α β : Type u} (b : β) :
  unchurch (@inr.{u} α β b) = Sum.inr b := rfl

@[simp]
theorem church_inl {α β : Type u} (a : α) :
  (church (Sum.inl a : Sum α β) : CSum.{u} α β) = @inl.{u} α β a := rfl

@[simp]
theorem church_inr {α β : Type u} (b : β) :
  (church (Sum.inr b : Sum α β) : CSum.{u} α β) = @inr.{u} α β b := rfl

-- Round-trip & Homomorphisms
@[simp]
theorem unchurch_church {α β : Type u} (s : Sum α β) :
  unchurch (church s) = s := by
  cases s <;> rfl

@[simp]
theorem unchurch_isLeft {α β : Type 0} (s : Sum α β) :
  CBool.unchurch (isLeft (church s)) = s.isLeft := by
  cases s <;> rfl

@[simp]
theorem unchurch_isRight {α β : Type 0} (s : Sum α β) :
  CBool.unchurch (isRight (church s)) = s.isRight
:= by
  cases s <;> rfl

@[simp]
theorem swap_inl {α β : Type u} (a : α) :
  @swap.{u} α β (@inl.{u} α β a) = @inr.{u} β α a
:= rfl

@[simp]
theorem swap_inr {α β : Type u} (b : β) :
  @swap.{u} α β (@inr.{u} α β b) = @inl.{u} β α b
:= rfl

theorem swap_swap {α β : Type u} (s : CSum.{u} α β) :
  @swap.{u} β α (@swap.{u} α β s) = (s : CSum.{u} α β)
:= rfl

theorem church_swap {α β : Type u} (s : Sum α β) :
  (church s.swap : CSum.{u} β α) = @swap.{u} α β (church s)
:= by
  cases s <;> rfl

theorem church_bimap {α β α' β' : Type u} (f : α → α') (g : β → β') (s : Sum α β) :
  (church (s.map f g) : CSum.{u} α' β') = @bimap.{u} α β α' β' f g (church s)
:= by
  cases s <;> rfl

-- Bifunctor laws
theorem bimap_id {α β : Type u} (s : CSum.{u} α β) :
  @bimap.{u} α β α β id id s = (s : CSum.{u} α β)
:= rfl

theorem bimap_comp {α β α' β' α'' β'' : Type u} (f₂ : α' → α'') (g₂ : β' → β'') (f₁ : α → α') (g₁ : β → β') (s : CSum.{u} α β) :
  @bimap.{u} α' β' α'' β'' f₂ g₂ (@bimap.{u} α β α' β' f₁ g₁ s) =
  @bimap.{u} α β α'' β'' (f₂ ∘ f₁) (g₂ ∘ g₁) s
:= rfl

end CSum

end Church
