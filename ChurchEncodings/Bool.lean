namespace Church

universe u

def CBool : Type (u + 1) :=
  ∀ {α : Type u}, α → α → α

namespace CBool

-- Functionality
def true : CBool.{u} :=
  fun a _ => a

def false : CBool.{u} :=
  fun _ b => b

def and (p q : CBool.{u}) : CBool.{u} :=
  fun a b => p (q a b) b

def or (p q : CBool.{u}) : CBool.{u} :=
  fun a b => p a (q a b)

def not (p : CBool.{u}) : CBool.{u} :=
  fun a b => p b a

def xor (p q : CBool.{u}) : CBool.{u} :=
  fun a b => p (q b a) (q a b)

def nand (p q : CBool.{u}) : CBool.{u} :=
  fun a b => p (q b a) a

def implies (p q : CBool.{u}) : CBool.{u} :=
  fun a b => p (q a b) a

def ifthen {α : Type u} (p : CBool.{u}) (a b : α) : α :=
  p a b

def church (b : Bool) : CBool.{u} :=
  if b then CBool.true else CBool.false

def unchurch (b : CBool.{0}) : Bool :=
  b Bool.true Bool.false

-- Sanity checks

-- Or
example :
  (unchurch (or true true)   == Bool.true) &&
  (unchurch (or true false)  == Bool.true) &&
  (unchurch (or false true)  == Bool.true) &&
  (unchurch (or false false) == Bool.false) = Bool.true
:= rfl

-- And
example :
  (unchurch (and true true)   == Bool.true)  &&
  (unchurch (and true false)  == Bool.false) &&
  (unchurch (and false true)  == Bool.false) &&
  (unchurch (and false false) == Bool.false) = Bool.true
:= rfl

-- Not
example :
  (unchurch (not true) == Bool.false) &&
  (unchurch (not false) == Bool.true) = Bool.true
:= rfl

-- Xor
example :
  (unchurch (xor true true)   == Bool.false) &&
  (unchurch (xor true false)  == Bool.true)  &&
  (unchurch (xor false true)  == Bool.true)  &&
  (unchurch (xor false false) == Bool.false) = Bool.true
:= rfl

-- Nand
example :
  (unchurch (nand true true)   == Bool.false) &&
  (unchurch (nand true false)  == Bool.true)  &&
  (unchurch (nand false true)  == Bool.true)  &&
  (unchurch (nand false false) == Bool.true) = Bool.true
:= rfl

-- Implies
example :
  (unchurch (implies true true)   == Bool.true) &&
  (unchurch (implies true false)  == Bool.false)  &&
  (unchurch (implies false true)  == Bool.true)  &&
  (unchurch (implies false false) == Bool.true) = Bool.true
:= rfl

-- Eliminator beta rules
@[simp]
theorem ifthen_true {α : Type u} (a b : α) :
    ifthen true a b = a := rfl

@[simp]
theorem ifthen_false {α : Type u} (a b : α) :
  ifthen false a b = b
:= rfl

@[simp]
theorem unchurch_true :
  unchurch true = Bool.true
:= rfl

@[simp]
theorem unchurch_false :
  unchurch false = Bool.false
:= rfl

@[simp]
theorem church_true :
  (church Bool.true : CBool.{u}) = (true : CBool.{u})
:= rfl

@[simp]
theorem church_false :
  (church Bool.false : CBool.{u}) = (false : CBool.{u})
:= rfl

-- Round-trip and Homomorphisms
@[simp]
theorem unchurch_church (b : Bool) :
  unchurch (church b) = b
:= by
  cases b <;> rfl

@[simp]
theorem unchurch_not (b : Bool) :
  unchurch (not (church b)) = !b
:= by
  cases b <;> rfl

@[simp]
theorem unchurch_and (a b : Bool) :
  let a' : CBool.{0} := church a
  let b' : CBool.{0} := church b
  unchurch (and a' b') = (a && b)
:= by
  cases a <;> cases b <;> rfl

@[simp]
theorem unchurch_or (a b : Bool) :
  let a' : CBool.{0} := church a
  let b' : CBool.{0} := church b
  unchurch (or a' b') = (a || b)
:= by
  cases a <;> cases b <;> rfl

@[simp]
theorem unchurch_xor (a b : Bool) :
  let a' : CBool.{0} := church a
  let b' : CBool.{0} := church b
  unchurch (xor a' b') = (a ^^ b)
:= by
  cases a <;> cases b <;> rfl

@[simp]
theorem unchurch_nand (a b : Bool) :
  let a' : CBool.{0} := church a
  let b' : CBool.{0} := church b
  unchurch (nand a' b') = !(a && b)
:= by
  cases a <;> cases b <;> rfl

@[simp]
theorem unchurch_implies (a b : Bool) :
  let a' : CBool.{0} := church a
  let b' : CBool.{0} := church b
  unchurch (implies a' b') = (!a || b)
:= by
  cases a <;> cases b <;> rfl

-- Definitional identities
theorem not_not (p : CBool.{u}) :
  (not (not p) : CBool.{u}) = (p : CBool.{u})
:= rfl

theorem and_true_left (p : CBool.{u}) :
  (and true p : CBool.{u}) = (p : CBool.{u})
:= rfl

theorem and_false_left (p : CBool.{u}) :
  (and false p : CBool.{u}) = (false : CBool.{u})
:= rfl

theorem or_true_left (p : CBool.{u}) :
  (or true p : CBool.{u}) = (true : CBool.{u})
:= rfl

theorem or_false_left (p : CBool.{u}) :
  (or false p : CBool.{u}) = (p : CBool.{u})
:= rfl

-- Boolean algebra & De Morgan's laws
theorem nand_eq_not_and (a b : Bool) :
  let a' : CBool.{u} := church a
  let b' : CBool.{u} := church b
  (nand a' b' : CBool.{u}) = (not (and a' b') : CBool.{u})
:= by
  cases a <;> cases b <;> rfl

theorem implies_eq_or_not (a b : Bool) :
  let a' : CBool.{u} := church a
  let b' : CBool.{u} := church b
  (implies a' b' : CBool.{u}) = (or (not a') b' : CBool.{u})
:= by
  cases a <;> cases b <;> rfl

theorem de_morgan_and (a b : Bool) :
  let a' : CBool.{u} := church a
  let b' : CBool.{u} := church b
  (not (and a' b') : CBool.{u}) = (or (not a') (not b') : CBool.{u})
:= by
  cases a <;> cases b <;> rfl

theorem de_morgan_or (a b : Bool) :
  let a' : CBool.{u} := church a
  let b' : CBool.{u} := church b
  (not (or a' b') : CBool.{u}) = (and (not a') (not b') : CBool.{u})
:= by
  cases a <;> cases b <;> rfl

end CBool

end Church
