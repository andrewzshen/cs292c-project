import ChurchEncodings.Bool
import ChurchEncodings.Pair

namespace Church

universe u

def CNat : Type (u + 1) :=
  ∀ {α : Type u}, (α → α) → α → α

namespace CNat

-- Functionality
def zero : CNat.{u} :=
  fun _ x => x

def succ (n : CNat.{u}) : CNat.{u} :=
  fun f x => f (n f x)

def one : CNat.{u} :=
  succ zero

def pred (n : CNat.{u}) : CNat.{u} :=
  fun f x => n (fun r i => i (r f)) (fun _ => x) id

def isZero (n : CNat.{u}) : CBool.{u} :=
  n (fun _ => CBool.false) CBool.true

-- Direct implementations
def add (m n : CNat.{u} ) : CNat.{u}  :=
  fun f x => m f (n f x)

def mul (m n : CNat.{u}) : CNat.{u} :=
  fun f x => m (n f) x

def exp (b n : CNat.{u}) : CNat.{u} :=
  fun f x => n b f x

-- There is a lambda calculus definition of division that is incredibly fucking long
def div (m : CNat.{u}) (n : CNat.{u}) : CNat.{u} :=
  sorry

-- Iterative implementations
def add' (m : CNat.{u}) (n : CNat.{u + 1}) : CNat.{u} :=
  n succ m

def mul' (m : CNat.{u}) (n : CNat.{u + 1}) : CNat.{u} :=
  n (add m) zero

def exp' (m : CNat.{u}) (n : CNat.{u + 1}) : CNat.{u} :=
  n (mul m) (succ zero)

-- There is a simpler lambda definiton of pred/sub using pairs TODO?
def sub' (m : CNat.{u}) (n : CNat.{u + 1}) : CNat.{u} :=
  n pred m

def church (n : Nat) : CNat.{u} :=
  match n with
  | 0 => zero
  | n + 1 => succ (church n)

def unchurch (n : CNat.{0}) : Nat :=
  n (· + 1) 0

-- Sanity checks
example : unchurch zero = 0 := rfl
example : unchurch one = 1 := rfl
example : unchurch (succ (succ zero)) = 2 := rfl

example : unchurch (pred zero) = 0 := rfl
example : unchurch (pred (church 1)) = 0 := rfl
example : unchurch (pred (church 5)) = 4 := rfl

example : unchurch (church 5) = 5 := rfl

example : unchurch (add (church 2) (church 3)) = 5 := rfl
example : unchurch (add (church 4) (church 7)) = 11 := rfl
example : unchurch (add' (church 2) (church 3)) = 5 := rfl
example : unchurch (add' (church 4) (church 7)) = 11 := rfl

example : unchurch (mul (church 3) (church 4)) = 12 := rfl
example : unchurch (mul (church 5) (church 6)) = 30 := rfl
example : unchurch (mul' (church 3) (church 4)) = 12 := rfl
example : unchurch (mul' (church 5) (church 6)) = 30 := rfl

example : unchurch (exp (church 2) (church 3)) = 8 := rfl
example : unchurch (exp (church 5) (church 0)) = 1 := rfl
example : unchurch (exp' (church 2) (church 3)) = 8 := rfl
example : unchurch (exp' (church 5) (church 0)) = 1 := rfl

-- Eliminator beta rules
@[simp]
theorem unchurch_zero :
  unchurch zero = 0
:= rfl

@[simp]
theorem unchurch_succ (n : CNat.{0}) :
  unchurch (succ n) = unchurch n + 1
:= rfl

@[simp]
theorem church_zero :
  (church 0 : CNat.{u}) = (zero : CNat.{u})
:= rfl

@[simp]
theorem church_succ (n : Nat) :
  (church (n + 1) : CNat.{u}) = (succ (church n) : CNat.{u})
:= rfl

-- Round-trip and Homomorphisms
@[simp]
theorem unchurch_church (n : Nat) :
  unchurch (church n) = n
:= by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem church_add (m n : Nat) :
  (church (m + n) : CNat.{u}) = @add (church m) (church n)
:= by
  induction m with
  | zero =>
    simp
    rfl
  | succ m ih =>
    simp [Nat.succ_add, ih]
    rfl

theorem church_mul (m n : Nat) :
  (church (m * n) : CNat.{u}) = @mul (church m) (church n)
:= by
  induction m with
  | zero =>
    simp
    rfl
  | succ m ih =>
    simp [Nat.succ_mul, Nat.add_comm, church_add, ih]
    rfl

theorem church_exp (b n : Nat) :
  (church (b ^ n) : CNat.{u}) = @exp (church b) (church n)
:= by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [Nat.pow_succ, Nat.mul_comm, church_mul, ih]
    rfl

@[simp]
theorem unchurch_add (m n : Nat) :
  unchurch (add (church m) (church n)) = m + n
:= by
  rw [← church_add, unchurch_church]

@[simp]
theorem unchurch_mul (m n : Nat) :
  unchurch (mul (church m) (church n)) = m * n
:= by
  rw [← church_mul, unchurch_church]

@[simp]
theorem unchurch_exp (b n : Nat) :
  unchurch (exp (church b) (church n)) = b ^ n
:= by
  rw [← church_exp, unchurch_church]

-- Definitions are equivalent
@[simp]
theorem add_eq_add' (m n : Nat) :
  (add (church m) (church n) : CNat.{u}) = @add' (church m) (church n)
:= by
  rw [← church_add]
  induction n with
  | zero => rfl
  | succ n ih =>
    change @succ.{u} (church (m + n)) = @succ.{u} (@add'.{u} (church m) (church n))
    rw [ih]

@[simp]
theorem mul_eq_mul' (m n : Nat) :
  (mul (church m) (church n) : CNat.{u}) = @mul' (church m) (church n)
:= by
  rw [← church_mul]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, church_add]
    change @add.{u} (church m) (church (m * n)) = @add.{u} (church m) (@mul'.{u} (church m) (church n))
    rw [ih]

@[simp]
theorem exp_eq_exp' (m n : Nat) :
  (exp (church m) (church n) : CNat.{u}) = @exp' (church m) (church n)
:= by
  rw [← church_exp]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm, church_mul]
    change @mul.{u} (church m) (church (m ^ n)) = @mul.{u} (church m) (@exp'.{u} (church m) (church n))
    rw [ih]

-- Definitional identities
theorem add_zero (x : CNat.{u}) :
  (add zero x : CNat.{u}) = (x : CNat.{u})
:= rfl

theorem mul_zero (x : CNat.{u}) :
  (mul zero x : CNat.{u}) = (zero : CNat.{u})
:= rfl

theorem mul_one (x : CNat.{u}) :
  (mul one x : CNat.{u}) = (x : CNat.{u})
:= rfl

-- Commutativity & Associativity
theorem add_comm (m n : Nat) :
  (add (church m) (church n) : CNat.{u}) =
  (add (church n) (church m) : CNat.{u})
:= by
  rw [← church_add, ← church_add, Nat.add_comm]

theorem add_assoc (m n k : Nat) :
  (add (add (church m) (church n)) (church k) : CNat.{u}) =
  (add (church m) (add (church n) (church k)) : CNat.{u})
:= by
  rw [← church_add, ← church_add, ← church_add, ← church_add, Nat.add_assoc]

theorem mul_comm (m n : Nat) :
  (mul (church m) (church n) : CNat.{u}) =
  (mul (church n) (church m) : CNat.{u})
:= by
  rw [← church_mul, ← church_mul, Nat.mul_comm]

theorem mul_assoc (m n k : Nat) :
  (mul (mul (church m) (church n)) (church k) : CNat.{u}) =
  (mul (church m) (mul (church n) (church k)) : CNat.{u})
:= by
  rw [← church_mul, ← church_mul, ← church_mul, ← church_mul, Nat.mul_assoc]

end CNat

end Church
