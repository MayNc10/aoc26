inductive Pos : Type where
|  one : Pos
|  succ : Pos -> Pos

def Pos.plus : Pos -> Pos -> Pos
  | Pos.one, k => Pos.succ k
  | Pos.succ n, k => Pos.succ (n.plus k)

instance : Add Pos where
  add := Pos.plus

def two : Pos := Pos.one + Pos.one

def Pos.toNat : Pos -> Nat
  | Pos.one => 1
  | Pos.succ n => n.toNat + 1

instance : ToString Pos where
  toString x := toString (x.toNat)

#eval two

def Pos.mul : Pos -> Pos -> Pos
  | Pos.one, k => k
  | Pos.succ n, k => n.mul k + k

instance : Mul Pos where
  mul := Pos.mul

instance : One Pos where
  one := Pos.one

#eval (1 : Pos)

instance : OfNat Pos (n + 1) where
  ofNat :=
    let rec natPlusOne : Nat -> Pos
      | 0 => Pos.one
      | k + 1 => Pos.succ (natPlusOne k)
    natPlusOne n

#eval (2 : Pos)

inductive Even : Type where
|  zero : Even
|  succ_2 : Even -> Even

def Even.plus : Even -> Even -> Even
  | zero, k => k
  | succ_2 n, k => succ_2 (n.plus k)

instance : Add Even where
  add := Even.plus

def Even.mul : Even -> Even -> Even
  | zero, _ => zero
  | succ_2 n, k => n.mul k + k + k

instance : Mul Even where
  mul := Even.mul

def Even.toNat : Even -> Nat
  | zero => 2
  | succ_2 n => n.toNat + 2

instance : ToString Even where
  toString x := toString (x.toNat)

instance : OfNat Even (n + 2) where
  ofNat :=
    let rec natTimesTwo : Nat -> Even
      | 0 => Even.zero
      | k + 1 => Even.succ_2 (natTimesTwo k)
    natTimesTwo n

#eval (2 : Even)

def List.sumOfContents [Add α] [Zero α] : List α -> α
  | [] => 0
  | x :: xs => x + xs.sumOfContents

def List.sumOfContentsNonempty [Add α] (xs: List α) (ok: xs.length > 0) : α :=
  let rest := xs[1...xs.length].toList
  if ok: rest.length > 0 then
    xs[0] + rest.sumOfContentsNonempty ok
  else
    xs[0]


#eval [0, 3, 4, 5].sumOfContents

def fourPos : List Pos := [1, 2, 3, 4]

#eval fourPos.sumOfContentsNonempty (by decide)

structure PPoint (α : Type) where
  x : α
  y : α

instance [Add α] : Add (PPoint α) where
  add p1 p2 := { x := p1.x + p2.x, y := p1.y + p2.y }

def addNatPos : Nat -> Pos -> Pos
  | 0, p => p
  | n + 1, p => Pos.succ (addNatPos n p)

def addPosNat : Pos -> Nat -> Pos := flip addNatPos

class HPlus (α : Type) (β : Type) (γ : outParam Type) where
  hPlus : α -> β -> γ

instance : HPlus Nat Pos Pos where
  hPlus := addNatPos

instance : HPlus Pos Nat Pos where
  hPlus := addPosNat

#eval HPlus.hPlus (3 : Pos) (5 : Nat)

@[default_instance]
instance [Add α] : HPlus α α α where
  hPlus := Add.add

#check HPlus.hPlus (5 : Nat)

instance [Mul α] : HMul (PPoint α) α (PPoint α) where
  hMul p s := { x := p.x * s, y := p.y * s}

def northernTrees : Array String := #["sloe", "birch", "elm", "oak"]

structure NonEmptyList (α : Type) : Type where
  head : α
  tail : List α

def NonEmptyList.get? : NonEmptyList α -> Nat -> Option α
  | xs, 0 => some xs.head
  | {head := _, tail := []}, _ + 1 => none
  | {head := _, tail := h :: t}, n + 1 => get? {head:= h, tail := t} n

abbrev NonEmptyList.inBounds (xs : NonEmptyList α) (i : Nat) : Prop :=
  i ≤ xs.tail.length

def NonEmptyList.get (xs : NonEmptyList α)
    (i : Nat) (ok : xs.inBounds i) : α :=
  match i with
  | 0 => xs.head
  | n + 1 => xs.tail[n]

instance : GetElem (NonEmptyList α) Nat α NonEmptyList.inBounds where
  getElem := NonEmptyList.get

instance [GetElem α Nat β valid] : GetElem α Pos β
    (fun col n => valid col n.toNat) where
  getElem (xs : α) (idx : Pos) ok := xs[idx.toNat]

inductive BinTree (α : Type) where
  | leaf : BinTree α
  | branch : BinTree α -> α -> BinTree α -> BinTree α

def eqBinTree [BEq α] : BinTree α -> BinTree α -> Bool
  | BinTree.leaf, BinTree.leaf => true
  | BinTree.branch l x r, BinTree.branch l2 x2 r2 =>
    x == x2 && eqBinTree l l2 && eqBinTree r r2
  | _, _ => false

instance [BEq α] : BEq (BinTree α) where
  beq := eqBinTree

def hashBinTree [Hashable α] : BinTree α -> UInt64
  | BinTree.leaf => 0
  | BinTree.branch left x right =>
    mixHash 1
      (mixHash (hashBinTree left)
        (mixHash (hash x)
          (hashBinTree right)))

instance [Hashable α] : Hashable (BinTree α) where
  hash := hashBinTree

instance : Append (NonEmptyList α) where
  append xs ys :=
    {head := xs.head, tail := xs.tail ++ ys.head :: ys.tail}

#eval (. + 5) <$> [1, 2, 3]

instance : Functor NonEmptyList where
  map f xs := {head := f xs.head, tail := f <$> xs.tail}

instance : Coe Pos Nat where
  coe x := x.toNat

#eval [1, 2, 3, 4].drop (2 : Pos)

instance : Coe (NonEmptyList α) (List α) where
  coe | { head := x, tail := xs} => x :: xs

instance : CoeDep (List α) (x :: xs) (NonEmptyList α) where
  coe := {head := x, tail := xs}

structure Monoid where
  Carrier : Type
  neutral : Carrier
  op : Carrier -> Carrier -> Carrier

def natMulMonoid : Monoid :=
  { Carrier := Nat, neutral := 1, op := (. * .) }

def natAddMonoid : Monoid :=
  { Carrier := Nat, neutral := 0, op := (· + ·) }

instance : CoeSort Monoid Type where
  coe m := m.Carrier

def foldMap (M : Monoid) (f : α -> M) (xs : List α) : M :=
  let rec go (soFar : M) : List α -> M
    | [] => soFar
    | y :: ys => go (M.op soFar (f y)) ys
  go M.neutral xs

structure Adder where
  howMuch : Nat

instance : CoeFun Adder (fun _ => Nat -> Nat) where
  coe a := (. + a.howMuch)

def add5 : Adder := ⟨5⟩

#eval add5 3
