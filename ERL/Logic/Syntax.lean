/- Scoped first-order tense syntax. Source I pp.4–5, II p.4, IV p.7. -/
namespace ERL.Logic

universe u v w

structure Sig where
  fn : Nat → Type u
  rel : Nat → Type v

inductive Term (S : Sig.{u,v}) (n : Nat) : Type (max u v) where
  | var : Fin n → Term S n
  | app : S.fn k → (Fin k → Term S n) → Term S n

inductive Atom (S : Sig.{u,v}) (n : Nat) : Type (max u v) where
  | eq : Term S n → Term S n → Atom S n
  | ex : Term S n → Atom S n
  | real : Term S n → Atom S n
  | rel : S.rel k → (Fin k → Term S n) → Atom S n

inductive Form (S : Sig.{u,v}) : Nat → Type (max u v) where
  | atom : Atom S n → Form S n
  | neg : Form S n → Form S n
  | imp : Form S n → Form S n → Form S n
  | all : Form S (n+1) → Form S n
  | future : Form S n → Form S n
  | past : Form S n → Form S n

def rename (r : Fin n → Fin m) : Term S n → Term S m
  | .var i => .var (r i)
  | .app f ts => .app f (fun i => rename r (ts i))

def substTerm (σ : Fin n → Term S m) : Term S n → Term S m
  | .var i => σ i
  | .app f ts => .app f (fun i => substTerm σ (ts i))

def liftSub (σ : Fin n → Term S m) : Fin (n+1) → Term S (m+1) :=
  Fin.cases (.var 0) (fun i => rename Fin.succ (σ i))

def substAtom (σ : Fin n → Term S m) : Atom S n → Atom S m
  | .eq a b => .eq (substTerm σ a) (substTerm σ b)
  | .ex a => .ex (substTerm σ a)
  | .real a => .real (substTerm σ a)
  | .rel r ts => .rel r (fun i => substTerm σ (ts i))

def substForm (σ : Fin n → Term S m) : Form S n → Form S m
  | .atom a => .atom (substAtom σ a)
  | .neg p => .neg (substForm σ p)
  | .imp p q => .imp (substForm σ p) (substForm σ q)
  | .all p => .all (substForm (liftSub σ) p)
  | .future p => .future (substForm σ p)
  | .past p => .past (substForm σ p)


/-- Existential tense operators are duals of the universal primitives. -/
def P (p : Form S n) : Form S n := .neg (.past (.neg p))
def F (p : Form S n) : Form S n := .neg (.future (.neg p))
def disj (p q : Form S n) : Form S n := .imp (.neg p) q
def conj (p q : Form S n) : Form S n := .neg (.imp p (.neg q))
def iffF (p q : Form S n) : Form S n := conj (.imp p q) (.imp q p)
def existsF (p : Form S (n+1)) : Form S n := .neg (.all (.neg p))
def existsE (p : Form S (n+1)) : Form S n := existsF (conj (.atom (.ex (.var 0))) p)
def allE (p : Form S (n+1)) : Form S n := .all (.imp (.atom (.ex (.var 0))) p)
def existsR (p : Form S (n+1)) : Form S n := existsF (conj (.atom (.real (.var 0))) p)
def allR (p : Form S (n+1)) : Form S n := .all (.imp (.atom (.real (.var 0))) p)

end ERL.Logic
