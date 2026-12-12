import ChurchEncodings.Bool

namespace Church

universe u

def COption (α : Type u) : Type (u + 1) :=
  ∀ {β : Type u}, (α → β) → β → β

namespace COption

-- Functionality
def none {α : Type u} : COption.{u} α :=
  fun _ n => n

def some {α : Type u} (a : α) : COption.{u} α :=
  fun s _ => s a

def isNone {α : Type u} (o : COption.{u} α) : CBool.{u} :=
  o (fun _ => CBool.false) CBool.true

def isSome {α : Type u} (o : COption.{u} α) : CBool.{u} :=
  o (fun _ => CBool.true) CBool.false

def getD {α : Type u} (o : COption.{u} α) (default : α) : α :=
  o (fun x => x) default

def church {α : Type u} (o : Option α) : COption.{u} α :=
  match o with
  | Option.none   => none
  | Option.some a => some a

def unchurch {α : Type u} (o : COption.{u} α) : Option α :=
  o Option.some Option.none

-- Sanity checks
example : unchurch (none : COption.{0} Nat) = Option.none := rfl
example : unchurch (some 42) = Option.some 42 := rfl

example : getD (none : COption.{0} Nat) 7 = 7 := rfl
example : getD (some 42) 7 = 42 := rfl

example : CBool.unchurch (isNone (none : COption.{0} Nat)) = true := rfl
example : CBool.unchurch (isSome (some 42)) = true := rfl

example : CBool.unchurch (isNone (none : COption.{0} Nat)) = true := rfl
example : CBool.unchurch (isSome (some 42)) = true := rfl

-- Eliminator beta rules
@[simp]
theorem unchurch_none {α : Type 0} :
  unchurch (@none.{0} α) = Option.none
:= rfl

@[simp]
theorem unchurch_some {α : Type 0} (x : α) :
  unchurch (@some.{0} α x) = Option.some x
:= rfl

@[simp]
theorem church_none {α : Type u} :
  (church (Option.none : Option α) : COption.{u} α) = @none.{u} α
:= rfl

@[simp]
theorem church_some {α : Type u} (x : α) :
  (church (Option.some x) : COption.{u} α) = @some.{u} α x
:= rfl

-- Round-trip & Homomorphisms
@[simp]
theorem unchurch_church {α : Type 0} (o : Option α) :
  unchurch (church o) = o
:= by
  cases o <;> rfl

@[simp]
theorem getD_none {α : Type u} (d : α) :
  @getD.{u} α (@none.{u} α) d = d
:= rfl

@[simp]
theorem getD_some {α : Type u} (x d : α) :
  @getD.{u} α (@some.{u} α x) d = x
:= rfl

@[simp]
theorem unchurch_isNone {α : Type 0} (o : Option α) :
  CBool.unchurch (isNone (church o)) = o.isNone
:= by
  cases o <;> rfl

@[simp]
theorem unchurch_isSome {α : Type 0} (o : Option α) :
  CBool.unchurch (isSome (church o)) = o.isSome
:= by
  cases o <;> rfl

end COption

end Church
