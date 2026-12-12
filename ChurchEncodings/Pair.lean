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

def swap {α β : Type u} (p : CPair.{u} α β) : CPair.{u} β α :=
  fun f => p (fun a b => f b a)

def map {α β α' β' : Type u} (g : α → α') (h : β → β') (p : CPair.{u} α β) : CPair.{u} α' β' :=
  fun f => p (fun a b => f (g a) (h b))

def curry {α β γ : Type u} (f : CPair.{u} α β → γ) (a : α) (b : β) : γ :=
  f (pair a b)

def uncurry {α β γ : Type u} (f : α → β → γ) (p : CPair.{u} α β) : γ :=
  p f

def church {α β : Type u} (p : α × β) : CPair α β :=
  fun f => f p.1 p.2

def unchurch {α β : Type u} (p : CPair.{u} α β) : (α × β) :=
  p (fun a b => (a, b))

-- Sanity checks
example : fst (pair 10 20) = 10 := rfl
example : snd (pair 10 20) = 20 := rfl

example : unchurch (pair 10 true) = (10, true) := rfl
example : unchurch (swap (pair 10 true)) = (true, 10) := rfl
example : unchurch (map (· + 1) (!·) (pair 10 true)) = (11, false) := rfl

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

-- Round-trip & Homomorphisms
@[simp]
theorem unchurch_church {α β : Type 0} (p : α × β) :
  unchurch (church p) = p
:= rfl

theorem pair_fst_snd {α β : Type u} (p : α × β) :
  @pair.{u} α β (@fst.{u} α β (church p)) (@snd.{u} α β (church p)) = (church p : CPair.{u} α β)
:= rfl

theorem swap_swap {α β : Type u} (p : CPair.{u} α β) :
  @swap.{u} β α (@swap.{u} α β p) = (p : CPair.{u} α β)
:= rfl

theorem fst_swap {α β : Type u} (p : CPair.{u} α β) :
  @fst.{u} β α (@swap.{u} α β p) = @snd.{u} α β p
:= rfl

theorem snd_swap {α β : Type u} (p : CPair.{u} α β) :
  @snd.{u} β α (@swap.{u} α β p) = @fst.{u} α β p
:= rfl

theorem church_swap {α β : Type u} (p : α × β) :
  (church p.swap : CPair.{u} β α) = @swap.{u} α β (church p)
:= rfl

theorem map_pair {α β α' β' : Type u} (g : α → α') (h : β → β') (a : α) (b : β) :
  @map.{u} α β α' β' g h (@pair.{u} α β a b) = @pair.{u} α' β' (g a) (h b)
:= rfl

theorem map_id {α β : Type u} (p : CPair.{u} α β) :
  @map.{u} α β α β id id p = (p : CPair.{u} α β)
:= rfl

theorem map_comp {α β α' β' α'' β'' : Type u}
  (g₁ : α → α') (g₂ : α' → α'') (h₁ : β → β') (h₂ : β' → β'') (p : CPair.{u} α β) :
  @map.{u} α β α'' β'' (g₂ ∘ g₁) (h₂ ∘ h₁) p =
  @map.{u} α' β' α'' β'' g₂ h₂ (@map.{u} α β α' β' g₁ h₁ p)
:= rfl

theorem church_map {α β α' β' : Type u} (g : α → α') (h : β → β') (p : α × β) :
  (church (Prod.map g h p) : CPair.{u} α' β') = @map.{u} α β α' β' g h (church p)
:= rfl

@[simp]
theorem curry_uncurry {α β γ : Type u} (f : α → β → γ) (a : α) (b : β) :
  @curry.{u} α β γ (@uncurry.{u} α β γ f) a b = f a b
:= rfl

@[simp]
theorem uncurry_curry {α β γ : Type u} (f : CPair.{u} α β → γ) (a : α) (b : β) :
  @uncurry.{u} α β γ (@curry.{u} α β γ f) (@pair.{u} α β a b) = f (@pair.{u} α β a b)
:= rfl

end CPair

end Church
