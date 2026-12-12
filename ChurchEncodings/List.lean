import ChurchEncodings.Bool
import ChurchEncodings.Option

namespace Church

universe u

def CList (α : Type u) : Type (u + 1) :=
    ∀ {β : Type u}, (α → β → β) → β → β

namespace CList

def nil {α : Type u} : CList.{u} α :=
    fun _ n => n

def cons {α : Type u} (h : α) (t : CList.{u} α) : CList.{u} α :=
    fun c n => c h (t c n)

def singleton {α : Type u} (h : α) : CList.{u} α :=
    fun c n => c h n

def foldr {α β : Type u} (c : α → β → β) (n : β) (l : CList.{u} α) : β :=
    l c n

def append {α : Type u} (l m : CList.{u} α) : CList.{u} α :=
    fun c n => l c (m c n)

def map {α β : Type u} (f : α → β) (l : CList.{u} α) : CList.{u} β :=
    fun c n => l (fun x acc => c (f x) acc) n

def filter {α : Type u} (p : α → CBool.{u}) (xs : CList.{u} α) : CList.{u} α :=
    fun c n => xs (fun x acc => p x (c x acc) acc) n

def isEmpty {α : Type u} (l : CList.{u} α) : CBool.{u} :=
    l (fun _ _ => CBool.false) CBool.true

def head {α : Type u} (l : CList.{u} α) : COption.{u} α :=
    l (fun x _ => COption.some x) COption.none

def tail {α : Type u} (l : CList.{u} α) : CList.{u} α :=
    fun c n =>
        l (fun h r g => g h (r c))
          (fun _ => n)
          (fun _ t => t)

def church {α : Type u} (xs : List α) : CList.{u} α :=
    match xs with
    | [] => nil
    | y :: ys => cons y (church ys)

def unchurch {α : Type u} (xs : CList.{u} α) : List α :=
    foldr (· :: ·) [] xs

-- Sanity checks
example : unchurch (append (church [1, 2]) (church [3, 4])) = [1, 2, 3, 4] := rfl

example : unchurch (map (· * 10) (church [1, 2, 3])) = [10, 20, 30] := rfl

example : unchurch (filter (fun x => CBool.church (x % 2 == 0)) (church [1, 2, 3, 4])) = [2, 4] := rfl

example : unchurch (tail (church [10, 20, 30])) = [20, 30] := rfl
example : unchurch (tail (church ([] : List Nat))) = [] := rfl

-- Eliminator beta rules
@[simp]
theorem foldr_nil {α β : Type u} (c : α → β → β) (n : β) :
    @foldr.{u} α β c n (@nil.{u} α) = n
:= rfl

@[simp]
theorem foldr_cons {α β : Type u} (c : α → β → β) (n : β) (h : α) (t : CList.{u} α) :
    @foldr.{u} α β c n (@cons.{u} α h t) = c h (@foldr.{u} α β c n t)
:= rfl

@[simp]
theorem unchurch_nil {α : Type u} :
    unchurch (@nil.{u} α) = []
:= rfl

@[simp]
theorem unchurch_cons {α : Type u} (h : α) (t : CList.{u} α) :
    unchurch (@cons.{u} α h t) = h :: unchurch t
:= rfl

@[simp]
theorem church_nil {α : Type u} :
    (church ([] : List α) : CList.{u} α) = @nil.{u} α
:= rfl

@[simp]
theorem church_cons {α : Type u} (h : α) (t : List α) :
    (church (h :: t) : CList.{u} α) = @cons.{u} α h (church t)
:= rfl

-- Round-trip & Homomorphisms
@[simp]
theorem unchurch_church {α : Type u} (xs : List α) :
    unchurch (church xs) = xs
:= by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp [ih]

theorem church_singleton {α : Type u} (x : α) :
    (church [x] : CList.{u} α) = @singleton.{u} α x
:= rfl

theorem church_append {α : Type u} (xs ys : List α) :
    (church (xs ++ ys) : CList.{u} α) = @append.{u} α (church xs) (church ys)
:= by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [ih]
    rfl

theorem church_map {α β : Type u} (f : α → β) (xs : List α) :
    (church (xs.map f) : CList.{u} β) = @map.{u} α β f (church xs)
:= by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        simp [ih]
        rfl

theorem church_filter {α : Type u} (p : α → Bool) (xs : List α) :
    (church (xs.filter p) : CList.{u} α) = @filter.{u} α (fun x => CBool.church (p x)) (church xs)
:= by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        funext β c n
        dsimp only [filter, cons, church]
        cases h : p x
        · simp [List.filter, CBool.church, h]
          exact congrFun (congrFun (congrFun ih β) c) n
        · simp [List.filter, CBool.church, h]
          exact congrArg (c x) (congrFun (congrFun (congrFun ih β) c) n)

@[simp]
theorem unchurch_append {α : Type u} (xs ys : List α) :
    unchurch (@append.{u} α (church xs) (church ys)) = xs ++ ys
:= by
    rw [← church_append, unchurch_church]

@[simp]
theorem unchurch_map {α β : Type u} (f : α → β) (xs : List α) :
    unchurch (@map.{u} α β f (church xs)) = xs.map f
:= by
    rw [← church_map, unchurch_church]

@[simp]
theorem unchurch_filter {α : Type u} (p : α → Bool) (xs : List α) :
    unchurch (@filter.{u} α (fun x => CBool.church (p x)) (church xs)) = xs.filter p
:= by
    rw [← church_filter, unchurch_church]

@[simp]
theorem unchurch_isEmpty {α : Type 0} (xs : List α) :
    CBool.unchurch (isEmpty (church xs)) = xs.isEmpty
:= by
    cases xs <;> rfl

@[simp]
theorem unchurch_head {α : Type 0} (xs : List α) :
    COption.unchurch (head (church xs)) = xs.head?
:= by
    cases xs <;> rfl

-- Tail laws
@[simp]
theorem tail_nil {α : Type u} :
    @tail.{u} α (@nil.{u} α) = @nil.{u} α
:= rfl

@[simp]
theorem tail_cons {α : Type u} (h : α) (t : List α) :
    @tail.{u} α (@cons.{u} α h (church t)) = (church t : CList.{u} α)
:= by
    induction t generalizing h with
    | nil => rfl
    | cons y ys ih =>
        change @cons.{u} α y (@tail.{u} α (@cons.{u} α y (church ys))) = @cons.{u} α y (church ys)
        rw [ih]

theorem church_tail {α : Type u} (xs : List α) :
    (church xs.tail : CList.{u} α) = @tail.{u} α (church xs)
:= by
    cases xs with
    | nil => rfl
    | cons y ys =>
        simp [tail_cons]

-- Monoid & Functor algebraic laws
theorem append_nil_left {α : Type u} (l : CList.{u} α) :
    @append.{u} α (@nil.{u} α) l = (l : CList.{u} α)
:= rfl

theorem append_nil_right {α : Type u} (xs : List α) :
    @append.{u} α (church xs) (@nil.{u} α) = (church xs : CList.{u} α)
:= by
    rw [← church_nil, ← church_append, List.append_nil]

theorem append_assoc {α : Type u} (xs ys zs : List α) :
    @append.{u} α (@append.{u} α (church xs) (church ys)) (church zs) =
    @append.{u} α (church xs) (@append.{u} α (church ys) (church zs))
:= by
  rw [← church_append, ← church_append, ← church_append, ← church_append, List.append_assoc]

theorem map_id {α : Type u} (l : CList.{u} α) :
    @map.{u} α α id l = (l : CList.{u} α)
:= rfl

theorem map_comp {α β γ : Type u} (g : β → γ) (f : α → β) (l : CList.{u} α) :
    @map.{u} α γ (g ∘ f) l = @map.{u} β γ g (@map.{u} α β f l)
:= rfl

end CList

end Church
