import Std.Data.HashMap

abbrev IsColor (color) := color = 'r' ∨ color = 'o' ∨ color = 'y' ∨ color = 'g' ∨ color = 'b' ∨ color = 'v'

def map_c (c : {c : Char // IsColor c}) : Int :=
  if h1 : c.val = 'r' then 0
  else if h2 : c.val = 'o' then 1
  else if h3 : c.val = 'y' then 2
  else if h4 : c.val = 'g' then 3
  else if h5 : c.val = 'b' then 4
  else if h6 : c.val = 'v' then 5
  else
    have imp : ¬ IsColor c.val := by simp[*]
    have f : False := by exact imp c.property
    nomatch f

def map_c_wrap (c : {c : Char // IsColor c}) : Int :=
  if c.val = 'r' then 6 else map_c c

def dist (c c_next: {c : Char // IsColor c}) : Int :=
  let diff := map_c c_next - map_c c
  if diff > 0 then diff else 6 + diff

def day2 : IO Unit := do
  let input <- (IO.FS.Stream.ofHandle (<- IO.FS.Handle.mk "Aoc26/Day2/day2.txt" IO.FS.Mode.read)).readToEnd

  let p1 := (<- input.chars.foldM (init := (0, ⟨'r', by decide⟩ )) fun (d, prev_c) c => do
    if h : IsColor c then
      --IO.println s!"current: {prev_c}, inst: {c}, total: {d}, next step: {dist prev_c ⟨c, h⟩}"
      return (d + dist prev_c ⟨c, h⟩, ⟨c, h⟩)
    else
      throw (IO.userError "char was not valid color")
    ).fst

  println! s!"p1: {p1}"

  let counts : Std.HashMap {c : Char // IsColor c} Nat <- input.chars.foldM ( fun map c =>
    if h : IsColor c then
      pure (Std.HashMap.alter map ⟨c, h⟩ (
        match · with
        | none => some (1 : Nat)
        | some count => some (count + 1 : Nat)
      ))
    else throw (IO.userError "char was not valid color")
  ) {}

  let filtered := counts.toArray.mergeSort (fun a b => map_c_wrap a.fst ≥ map_c_wrap b.fst) |>
    Array.filter (fun (c, count) => count > 0)

  let p2 := (filtered.foldl (init := (0, ⟨'r', by decide⟩)) (fun (total, prev_c) (c, count)  =>
    ((total + dist prev_c c) + (count - 1) * 6, c)
  )).1

  println! s!"p2: {p2}"
