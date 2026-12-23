def natOrString3 (b : Bool) : if b then Nat else String :=
  match b with
  | true => (3 : Nat)
  | false => "three"

inductive Vect (α : Type u) : Nat -> Type u where
  | nil : Vect α 0
  | cons : α -> Vect α n -> Vect α (n + 1)

def exampleNumbers : Vect String 3 :=
  .cons "one" (.cons "two" (.cons "three" .nil))

def Vect.replicate (n : Nat) (x : α) : Vect α n :=
  match n with
  | 0 => .nil
  | k + 1 => .cons x (replicate k x)

def Vect.zip : Vect α n -> Vect β n -> Vect (α × β) n
  | .nil, .nil => .nil
  | .cons x xs, .cons y ys => .cons (x, y) (zip xs ys)

def Vect.map (f : α -> β) : Vect α n -> Vect β n
  | .nil => .nil
  | .cons x xs => .cons (f x) (map f xs)

def Vect.zipWith (f : α -> β -> γ) : Vect α n -> Vect β n -> Vect γ n
  | .nil, nil => .nil
  | .cons x xs, .cons y ys => .cons (f x y) (zipWith f xs ys)

def Vect.unzip : Vect (α × β) n -> Vect α n × Vect β n
  | .nil => (.nil, .nil)
  | .cons p ps => (.cons (p.fst) (unzip ps).fst, .cons (p.snd) (unzip ps).snd)

def Vect.push : Vect α n -> α -> Vect α (n + 1)
  | .nil, y => .cons y .nil
  | .cons x xs, y => .cons x (push xs y)

-- terrible!
def Vect.reverseBad : Vect α n -> Vect α n -- this is O(n^2) because of the push
  | .nil => .nil
  | .cons x xs => push (xs.reverseBad) x

theorem Vect.ident : Vect α n = Vect α (0 + n) := by rw [Nat.zero_add]

theorem Vect.reflexive : Vect α (n + m) = Vect α (m + n) := by rw [Nat.add_comm]

theorem Vect.assoc : Vect α (a + (b + c)) = Vect α (a + b + c) := by rw [Nat.add_assoc]

def Vect.moveSome: (n m c: Nat) -> Vect α (n + c) -> Vect α m -> Vect α (c + m)
  | _, _, 0, _, y => Vect.ident ▸ y
  | n, m, k + 1, .cons x xs, y =>
    Vect.assoc ▸ moveSome (n) (1 + m) (k) xs (Vect.reflexive ▸ Vect.cons x y)

def Vect.reverse (x: Vect α n) : Vect α n := Vect.moveSome 0 0 n (Vect.ident ▸ x) .nil

#eval Vect.reverse exampleNumbers

def Vect.drop : (n : Nat) -> Vect α (k + n) -> Vect α k
  | 0, x => x
  | m + 1, .cons _ xs => Vect.drop m xs

#eval Vect.drop 2 exampleNumbers

def Vect.take (n : Nat) (x : Vect α (k + n)) : Vect α n := Vect.moveSome k 0 n x .nil

#eval Vect.take 2 exampleNumbers
