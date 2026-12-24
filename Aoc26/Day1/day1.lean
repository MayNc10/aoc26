import Mathlib.Tactic.Push
import Mathlib.Tactic.Set
import Std.Data.HashMap

def count_occurances (in_arr : Array Int) : Std.HashMap Int Nat :=
  in_arr.foldl ( fun map num => Std.HashMap.alter map num (
    match · with
    | none => some (1 : Nat)
    | some count => some (count + 1 : Nat)
  )) {}

theorem count_occurances_correct (arr : Array Int) (n : Int) :
  (count_occurances arr).getD n 0 = some (arr.count n) := by
  simp [count_occurances]
  rw [<-Array.count_toList]
  set l := arr.toList
  rw [<-l.take_length]
  refine Array.foldl_induction (motive := fun idx acc => Std.HashMap.getD acc n 0 = (arr.toList.take idx).count n) ?base ?step
  · -- base
    rw [List.take_zero]
    rw [List.count_nil]
    rw [Std.HashMap.getD_empty]
  · -- step
    intro idx map
    rw [List.take_add_one]
    rw [List.count_append]
    simp
    rw [List.count_singleton]
    intro ih
    rw [<-ih]
    rw [Std.HashMap.getD_alter]
    by_cases is_n : arr[idx] = n
    · -- is n
      rw [<-Fin.getElem_fin]
      simp [is_n]
      split
      . case h_1 x heq =>
        simp at heq
        rw [Std.HashMap.getD_eq_fallback]
        simp
        apply heq
      . case h_2 x count heq =>
        skip
        rw [Std.HashMap.getD_eq_getD_getElem?]
        simp
        rw [heq]
        rw [Option.getD_some]
    · -- is not n
      simp
      rw [<-Fin.getElem_fin]
      rw [ite_eq_right is_n]
      simp
      rw [Fin.getElem_fin] at is_n
      apply is_n



def counts_sorted_high (counts : Std.HashMap Int Nat) : Array Int :=
  counts.keysArray.attach.mergeSort (fun a b =>
    have : a.val ∈ counts := by apply Std.HashMap.mem_keysArray.mp a.property
    have : b.val ∈ counts := by apply Std.HashMap.mem_keysArray.mp b.property
    counts[a.val] ≥ counts[b.val]
  ) |>.map (·.val)

def day1p1 (in_arr : Array Int) : Int :=
  let counts : Std.HashMap Int Nat := count_occurances in_arr

  let counts_high := counts_sorted_high counts

  counts_high[0]! * counts_high[1]! * counts_high[2]!

def day1p2 (in_arr : Array Int) : Int :=
  let counts : Std.HashMap Int Nat := count_occurances in_arr

  let counts_high := counts_sorted_high counts

  counts_high[counts_high.size - 1]!
    * counts_high[counts_high.size - 2]!
    * counts_high[counts_high.size - 3]!

def day1 : IO Unit := do
  let input <- (IO.FS.Stream.ofHandle (<- IO.FS.Handle.mk "Aoc26/Day1/day1.txt" IO.FS.Mode.read)).readToEnd
  let in_arr := (input.lines.map String.Slice.toInt!).ensureTermination.toArray

  let p1 := day1p1 in_arr
  println! s!"p1: {p1}"

  let p2 := day1p2 in_arr

  println! s!"p2: {p2}"
  pure ()
