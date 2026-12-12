namespace Church

universe u

def CPair (α β : Type u) : Type (u + 1) :=
  ∀ {γ : Type u}, (α → β → γ) → γ

namespace CPair

def pair {α β : Type u} (x : α) (y : β) : CPair α β :=
  fun z => z x y

def fst {α β : Type u} (p : CPair α β) : α :=
  p (fun x _ => x)

def snd {α β : Type u} (p : CPair α β) : β :=
  p (fun _ y => y)

def church {α β : Type u} (p : α × β) : CPair α β :=
  fun f => f p.1 p.2

def unchurch {α β : Type u} (p : CPair.{u} α β) : (α × β) :=
  p (fun a b => (a, b))

-- Sanity checks
example : fst (pair 10 20) = 10 := rfl
example : snd (pair 10 20) = 20 := rfl


-- Eliminator beta rules
@[simp]
theorem fst_pair {α β : Type u} (a : α) (b : β) :
  fst (pair a b) = a
:= rfl

@[simp]
theorem snd_pair {α β : Type u} (a : α) (b : β) :
  snd (pair a b) = b
:= rfl

@[simp]
theorem unchurch_pair {α β : Type 0} (a : α) (b : β) :
  unchurch (@pair.{0} α β a b) = (a, b)
:= rfl

@[simp]
theorem church_pair {α β : Type u} (a : α) (b : β) :
  (church (a, b) : CPair.{u} α β) = @pair.{u} α β a b
:= rfl

-- Round-trip adequacy
@[simp]
theorem unchurch_church {α β : Type 0} (p : α × β) :
  unchurch (church p) = p
:= rfl

-- Eta expansion
theorem pair_fst_snd {α β : Type u} (p : α × β) :
  @pair.{u} α β (@fst.{u} α β (church p)) (@snd.{u} α β (church p)) = (church p : CPair.{u} α β)
:= rfl

end CPair

end Church
