-- bad
def NonTail.sum : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sum xs

def Tail.sumHelper (soFar : Nat) : List Nat -> Nat
  | [] => soFar
  | x :: xs => sumHelper (x + soFar) xs

def Tail.sum (xs : List Nat) : Nat :=
  Tail.sumHelper 0 xs

def NonTail.reverse : List α -> List α
  | [] => []
  | x :: xs => reverse xs ++ [x]

def Tail.reverseHelper (soFar : List α) : List α -> List α
  | [] => soFar
  | x :: xs => reverseHelper (x :: soFar) xs

def Tail.reverse (xs : List α) : List α :=
  Tail.reverseHelper [] xs

def Tail.filterHelper (soFar : List α) (p : α -> Bool) : List α -> List α
  | [] => soFar
  | x :: xs =>
    if p x then
      filterHelper (x :: soFar) p xs
    else
      filterHelper soFar p xs

def Tail.filter (p : α -> Bool) (x : List α) : List α :=
  Tail.reverse (Tail.filterHelper [] p x) -- have to reverse the list

theorem non_tail_sum_eq_helper_accum (xs : List Nat) :
    (n : Nat) → n + NonTail.sum xs = Tail.sumHelper n xs := by
  induction xs with
  | nil => intro n <;> rfl
  | cons y ys ih =>
      intro n
      simp [NonTail.sum, Tail.sumHelper]
      rw [<-Nat.add_assoc]
      rw [Nat.add_comm y n]
      exact ih (n + y)

theorem non_tail_sum_eq_tail_sum : NonTail.sum = Tail.sum := by
  funext xs
  simp [Tail.sum]
  rw [<-Nat.zero_add (NonTail.sum xs)]
  exact non_tail_sum_eq_helper_accum xs 0

theorem zero_add (n : Nat) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ k ih => rfl

theorem non_tail_reverse_eq_tail_reverse_helper (x : List α) :
    (xs : List α) -> NonTail.reverse x ++ xs  = Tail.reverseHelper xs x := by
  induction x with
  | nil => simp [NonTail.reverse, Tail.reverseHelper]
  | cons y ys ih =>
    intro xs
    simp [NonTail.reverse, Tail.reverseHelper]
    exact ih (y :: xs)

theorem non_tail_reverse_eq_tail_reverse :
    @NonTail.reverse = @Tail.reverse := by
  funext α xs
  simp [Tail.reverse]
  rw [<-List.append_nil (NonTail.reverse xs)]
  exact non_tail_reverse_eq_tail_reverse_helper xs []

inductive IsThree : Nat -> Prop where
  | isThree : IsThree 3

inductive IsFive : Nat -> Prop where
  | isFive : IsFive 5

theorem three_plus_two_five : IsThree n -> IsFive (n + 2) := by
  intro three
  cases three with
  | isThree => constructor

theorem four_is_not_three : ¬ IsThree 4 := by
  intro h
  cases h

def arrayMapHelper (f : α -> β) (arr : Array α)
    (soFar : Array β) (i : Nat) : Array β :=
  if inBounds : i < arr.size then
    arrayMapHelper f arr (soFar.push (f arr[i])) (i + 1)
  else soFar
termination_by arr.size - i -- not necessary

def Array.map_custom (f : α -> β) (arr : Array α) : Array β :=
  arrayMapHelper f arr Array.empty 0

def findHelper (arr : Array α) (p : α -> Bool) (i : Nat) :
    Option (Nat × α) :=
  if h : i < arr.size then
    let x := arr[i]
    if p x then
      some (i, x)
    else findHelper arr p (i + 1)
  else none
termination_by?

def Array.find_idx (arr : Array α) (p : α -> Bool) :
    Option (Nat × α) :=
  findHelper arr p 0

def forMHelper [Monad m] (arr : Array α) (f : α -> m PUnit)
    (soFar : m PUnit) (i : Nat) : m PUnit :=
  if h : i < arr.size then
    soFar >>= fun () => forMHelper arr f (f arr[i]) (i + 1)
  else
    soFar
termination_by arr.size - i

instance [Monad m] : ForM m (Array α) α where
    forM (arr : Array α) (f : α -> m PUnit) := forMHelper arr f (pure PUnit.unit : m PUnit) 0

def merge [Ord α] (xs : List α) (ys : List α) : List α :=
    match xs, ys with
    | [], _ => ys
    | _, [] => xs
    | x' :: xs', y' :: ys' =>
      match Ord.compare x' y' with
      | .lt | .eq => x' :: merge xs' (y' :: ys')
      | .gt => y' :: merge (x' :: xs') ys'

def splitList (lst : List α) : (List α × List α) :=
  match lst with
  | [] => ([], [])
  | x :: xs =>
    let (a, b) := splitList xs
    (x :: b, a)

theorem Nat.le_succ_of_le_two : n ≤ m -> n ≤ m + 1 := by
  --intro h
  --induction h with
  --| refl => constructor ; constructor
  --| step _ ih => constructor ; assumption
  intro h <;> induction h <;> repeat (first | constructor | assumption)

theorem splitList_shorter_le (lst : List α) :
    (splitList lst).fst.length ≤ lst.length ∧
      (splitList lst).snd.length ≤ lst.length := by
  induction lst with
  | nil => simp [splitList]
  | cons x xs ih =>
    simp [splitList]
    cases ih
    constructor
    case left => assumption
    case right =>
      apply Nat.le_succ_of_le
      assumption

theorem splitList_shorter_le_f (lst : List α) :
    (splitList lst).fst.length ≤ lst.length ∧
      (splitList lst).snd.length ≤ lst.length := by
  fun_induction splitList with
  | case1 => simp
  | case2 x xs a b splitEq ih =>
    rw [splitEq] at ih
    simp +arith [ih, Nat.le_add_right_of_le]

theorem splitList_shorter (lst : List α) (_ : lst.length ≥ 2) :
    (splitList lst).fst.length < lst.length ∧
      (splitList lst).snd.length < lst.length := by
  match lst with
  | x :: y :: xs =>
    simp +arith [splitList]
    apply splitList_shorter_le

def mergeSort [Ord α] (xs : List α) : List α :=
  if h : xs.length < 2 then
    xs
  else
    let halves := splitList xs
    have h_len : 2 ≤ xs.length  := by apply Nat.ge_of_not_lt ; assumption

    have h1 : (splitList xs).fst.length < xs.length := by
      apply splitList_shorter xs h_len |>.left
    have h2 : (splitList xs).snd.length < xs.length := by
      apply splitList_shorter xs h_len |>.right


    merge (mergeSort halves.fst) (mergeSort halves.snd)
termination_by xs.length

def div (n k : Nat) (ok : k ≠ 0) : Nat :=
  if n < k then
    0
  else
    1 + div (n - k) k ok

def Fin.next? (f : Fin n) : Option (Fin n) :=
  if h : f + 1 < n then
    some { val := f + 1, isLt := h}
  else
    none

#eval (3 : Fin 8).next?
#eval (7 : Fin 8).next?

#check dbgTraceIfShared

def insertSorted [Ord α] (arr : Array α) (i : Fin arr.size) : Array α :=
  match i with
  | ⟨0, _⟩ => arr
  | ⟨i' + 1, lt⟩ =>
    match Ord.compare arr[i'] arr[i] with
    | .lt | .eq => arr
    | .gt =>
      insertSorted (arr.swap i' i) ⟨i', by simp[Array.size_swap] <;> simp [Nat.lt_of_add_right_lt lt]⟩

theorem insert_sorted_size_eq [Ord α] (arr : Array α) (i : Fin arr.size) :
    (insertSorted arr i).size = arr.size := by
    fun_induction insertSorted with
    | case1 arr => rfl
    | case2 arr i this isLt => rw [isLt]
    | case3 arr i this isEq => rw [isEq]
    | case4 arr i this isGt ih => rw [isGt] <;> simp <;> rw [ih] <;> simp [Array.size_swap]


def insertionSortLoop [Ord α] (arr : Array α) (i : Nat) : Array α :=
  if h : i < arr.size then
    have : (0 < arr.size - i) := by
      apply Nat.zero_lt_sub_of_lt h
    have : (insertSorted arr ⟨i, h⟩).size - (i + 1) < arr.size - i := by
      simp [insert_sorted_size_eq]
      simp [Nat.sub_add_eq]
      apply Nat.sub_lt this (Nat.zero_lt_one)
    insertionSortLoop (insertSorted arr ⟨i, h⟩) (i + 1)
  else
    arr
termination_by arr.size - i

theorem add_does_not_decrease (x y : Nat) : x ≤ x + y := by simp
theorem add_nonzero_is_not_zero (x y : Nat) : x ≠ 0 -> y ≠ 0 -> x + y ≠ 0 := by
  intro h1 h2
  --
  let add_dnd_x := add_does_not_decrease x y
  rw [Nat.ne_zero_iff_zero_lt] at h1
  let not_le_zero := (Nat.lt_le_asymm (Nat.lt_of_lt_of_le h1 add_dnd_x))
  rw [Nat.not_le] at not_le_zero
  apply Nat.ne_zero_iff_zero_lt.mpr not_le_zero

def Pos : Type := {x : Nat // x ≠ 0}

instance : ToString Pos where
  toString p := toString p.val

instance : Add Pos where
  add p1 p2 := {val := p1.val + p2.val, property := add_nonzero_is_not_zero p1.val p2.val p1.property p2.property}

instance : Mul Pos where
  mul p1 p2 := {val := p1.val * p2.val, property := Nat.mul_ne_zero p1.property p2.property}
