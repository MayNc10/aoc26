import Std.Data.HashMap

import Aoc26.Utility.count_occurances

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
