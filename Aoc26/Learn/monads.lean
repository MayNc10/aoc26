def andThen (opt: Option α) (next : α -> Option β) : Option β :=
  match opt with
  | none => none
  | some x => next x

def firstThird (xs : List α) : Option (α × α) :=
  andThen xs[0]? (fun first =>
    andThen xs[2]? (fun third =>
      some (first, third)))

infixl:55 "~~>" => andThen

def firstThirdInfix (xs : List α) : Option (α × α) :=
  xs[0]? ~~> fun first =>
  xs[2]? ~~> fun third =>
  some (first, third)

def getList (xs : List α) (i : Nat) : Except String α :=
  match xs[i]? with
  | none => Except.error s!"Index {i} not found (maximum is {xs.length - 1})"
  | some x => Except.ok x

def andThen' (attempt: Except e α) (next : α -> Except e β) : Except e β :=
  match attempt with
  | Except.error msg => Except.error msg
  | Except.ok x => next x

def firstThird' (xs : List α) : Except String (α × α) :=
  andThen' (getList xs 0) fun first =>
  andThen' (getList xs 2) fun third =>
  Except.ok (first, third)

def FirstThirdM [Monad m] (lookup : List α -> Nat -> m α)
  (xs : List α) : m (α × α) :=
  lookup xs 0 >>= fun first =>
  lookup xs 2 >>= fun third =>
  pure (first, third)

def State (σ : Type) (α : Type) : Type :=
  σ -> (σ × α)

def get : State σ σ :=
  fun s => (s, s)

def set (s : σ) : State σ Unit :=
  fun _ => (s, ())

instance : Monad (State σ) where
  pure x := fun s => (s, x)
  bind first next :=
    fun s =>
      let (s', x) := first s
      next x s'

def increment (howMuch : Int) : State Int Int :=
  get >>= fun i =>
  set (i + howMuch) >>= fun () =>
  pure i

#eval List.mapM increment [1, 2, 3, 4] 0

inductive Expr (op : Type) where
  | const : Int -> Expr op
  | prim : op -> Expr op -> Expr op -> Expr op

inductive Arith where
  | plus
  | minus
  | times
  | div

def applyPrimOption : Arith -> Int -> Int -> Option Int
  | Arith.plus, x, y => pure (x + y)
  | Arith.minus, x, y => pure (x - y)
  | Arith.times, x, y => pure (x * y)
  | Arith.div, x, y =>
    if y == 0 then
      none
    else pure (x / y)

def applyPrimExcept : Arith -> Int -> Int -> Except String Int
  | Arith.plus, x, y => pure (x + y)
  | Arith.minus, x, y => pure (x - y)
  | Arith.times, x, y => pure (x * y)
  | Arith.div, x, y =>
    if y == 0 then
      Except.error s!"Tried to divide {x} by zero"
    else pure (x / y)

def evaluateM [Monad m]
  (applyPrim : Arith -> Int -> Int -> m Int) :
  Expr Arith -> m Int
| Expr.const i => pure i
| Expr.prim p e1 e2 =>
  evaluateM applyPrim e1 >>= fun v1 =>
  evaluateM applyPrim e2 >>= fun v2 =>
  applyPrim p v1 v2

inductive Many (α : Type) where
  | none : Many α
  | more : α -> (Unit -> Many α) -> Many α

def Many.one (x : α) : Many α := Many.more x (fun () => Many.none)

def Many.union : Many α -> Many α -> Many α
  | Many.none, ys => ys
  | Many.more x xs, ys => Many.more x (fun () => union (xs ()) ys)

def Many.fromList : List α -> Many α
  | [] => Many.none
  | x :: xs => Many.more x (fun () => fromList xs)

def Many.take : Nat -> Many α -> List α
  | 0, _ => []
  | _ + 1, Many.none => []
  | n + 1, Many.more x xs => x :: (xs ()).take n

def Many.takeAll : Many α -> List α
  | Many.none => []
  | Many.more x xs => x :: (xs ()).takeAll

def Many.bind : Many α -> (α -> Many β) -> Many β
  | Many.none, _ => Many.none
  | Many.more x xs, f =>
    (f x).union (bind (xs ()) f)

instance : Monad Many where
  pure := Many.one
  bind := Many.bind

def addsTo(goal : Nat) : List Nat -> Many (List Nat)
  | [] =>
    if goal == 0 then
      pure []
    else
      Many.none
  | x :: xs =>
    if x > goal then
      addsTo goal xs
    else
      (addsTo goal xs).union
        (addsTo (goal - x) xs >>= fun answer =>
         pure (x :: answer))

def Reader (ρ : Type) (α : Type) : Type := ρ -> α

def read: Reader ρ ρ := fun env => env

def Reader.pure (x : α) : Reader ρ α := fun _ => x

def Reader.bind
    (result : Reader ρ α)
    (next: α -> Reader ρ β) : Reader ρ β :=
  fun env => next (result env) env

instance : Monad (Reader ρ) where
  pure x := fun _ => x
  bind x f := fun env => f (x env) env

#print Nat

#print IO

#print EIO
