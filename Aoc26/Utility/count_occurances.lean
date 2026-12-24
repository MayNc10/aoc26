module

import Mathlib.Tactic.Push
import Mathlib.Tactic.Set
public import Std.Data.HashMap

public def count_occurances (in_arr : Array Int) : Std.HashMap Int Nat :=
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
