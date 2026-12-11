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

end CList

end Church

-- Sanity checks
open Church Church.CList

example : unchurch (append (church [1, 2]) (church [3, 4])) = [1, 2, 3, 4] := rfl

example : unchurch (map (· * 10) (church [1, 2, 3])) = [10, 20, 30] := rfl

def isEven (n : Nat) : CBool :=
    CBool.church (n % 2 == 0)

example : unchurch (filter isEven (church [1, 2, 3, 4])) = [2, 4] := rfl

example : unchurch (tail (church [10, 20, 30])) = [20, 30] := rfl
example : unchurch (tail (church ([] : List Nat))) = [] := rfl
