import Std.Data.HashMap

def day1 : IO Unit := do
  let input <- (IO.FS.Stream.ofHandle (<- IO.FS.Handle.mk "Aoc26/Day1/day1.txt" IO.FS.Mode.read)).readToEnd
  let in_arr := (input.lines.map String.Slice.toInt!).ensureTermination.toArray
  let counts : Std.HashMap Int Nat := in_arr.foldl ( fun map num => Std.HashMap.alter map num (
    match · with
    | none => some (1 : Nat)
    | some count => some (count + 1 : Nat)
  )) {}

  let counts_high := counts.keysArray.attach.mergeSort (fun a b =>
    have : a.val ∈ counts := by apply Std.HashMap.mem_keysArray.mp a.property
    have : b.val ∈ counts := by apply Std.HashMap.mem_keysArray.mp b.property
    counts[a.val] ≥ counts[b.val]
  ) |>.map (·.val)

  let p1_ans := counts_high[0]! * counts_high[1]! * counts_high[2]!
  println! s!"p1: {p1_ans}"

  let p2_ans := counts_high[counts_high.size - 1]!
    * counts_high[counts_high.size - 2]!
    * counts_high[counts_high.size - 3]!

  println! s!"p2: {p2_ans}"
  pure ()
