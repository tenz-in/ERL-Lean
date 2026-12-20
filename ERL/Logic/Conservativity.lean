import ERL.Logic.Calculus

/- Phase 0 I-05, ERL I Theorem 5, pp. 16–17. Syntactic erasure into
   the represented logical calculus without ER axioms. The scoped calculus
   uses intrinsic capture avoidance and split rigidity schemas. -/
namespace ERL.Logic.Conservativity
open ERL.Logic.Calculus

inductive Base (S : Sig) : {n : Nat} → Form S n → Prop where
  | taut {n} (p : BoolForm) (v : Nat → Form S n)
      (h : ∀ w : Nat → Prop, eval w p) : Base S (substProp v p)
  | inst {n} (p : Form S (n+1)) (a : Term S n) : Base S (.imp (.all p) (ERL.Logic.Calculus.inst p a))
  | dist {n} (p : Form S n) (q : Form S (n+1)) :
      Base S (.imp (.all (.imp (weak p) q)) (.imp p (.all q)))
  | refl {n} (a : Term S n) : Base S (.atom (.eq a a))
  | replace {n} (p : Form S (n+1)) (a b : Term S n) :
      Base S (.imp (.atom (.eq a b)) (.imp (inst p a) (inst p b)))
  | rigidF {n} (a b : Term S n) : Base S (.imp (.atom (.eq a b)) (.future (.atom (.eq a b))))
  | rigidH {n} (a b : Term S n) : Base S (.imp (.atom (.eq a b)) (.past (.atom (.eq a b))))
  | neqF {n} (a b : Term S n) : Base S (.imp (.neg (.atom (.eq a b))) (.future (.neg (.atom (.eq a b)))))
  | neqH {n} (a b : Term S n) : Base S (.imp (.neg (.atom (.eq a b))) (.past (.neg (.atom (.eq a b)))))
  | kF {n} (p q : Form S n) : Base S (.imp (.future (.imp p q)) (.imp (.future p) (.future q)))
  | kH {n} (p q : Form S n) : Base S (.imp (.past (.imp p q)) (.imp (.past p) (.past q)))
  | fourF {n} (p : Form S n) : Base S (.imp (.future p) (.future (.future p)))
  | fourH {n} (p : Form S n) : Base S (.imp (.past p) (.past (.past p)))
  | tcF {n} (p : Form S n) : Base S (.imp p (.future (P p)))
  | tcH {n} (p : Form S n) : Base S (.imp p (.past (F p)))
  | nbP {n} (p : Form S n) : Base S (.imp (P (F p)) (disj (P p) (disj p (F p))))
  | nbM {n} (p : Form S n) : Base S (.imp (F (P p)) (disj (F p) (disj p (P p))))
  | bfF {n} (p : Form S (n+1)) : Base S (.imp (.all (.future p)) (.future (.all p)))
  | cbfF {n} (p : Form S (n+1)) : Base S (.imp (.future (.all p)) (.all (.future p)))
  | bfH {n} (p : Form S (n+1)) : Base S (.imp (.all (.past p)) (.past (.all p)))
  | cbfH {n} (p : Form S (n+1)) : Base S (.imp (.past (.all p)) (.all (.past p)))


  | mp {n} {p q : Form S n} : Base S (.imp p q) → Base S p → Base S q
  | gen {n} {p : Form S (n+1)} : Base S p → Base S (.all p)
  | necF {n} {p : Form S n} : Base S p → Base S (.future p)
  | necH {n} {p : Form S n} : Base S p → Base S (.past p)

def eraseAtom : Atom S n → Form S n
  | .ex a | .real a => .atom (.eq a a)
  | a => .atom a

def erase : Form S n → Form S n
  | .atom a => eraseAtom a
  | .neg p => .neg (erase p)
  | .imp p q => .imp (erase p) (erase q)
  | .all p => .all (erase p)
  | .future p => .future (erase p)
  | .past p => .past (erase p)

theorem eraseAtom_subst (σ : Fin n → Term S m) (a : Atom S n) :
    eraseAtom (substAtom σ a) = substForm σ (eraseAtom a) := by
  cases a <;> rfl

theorem erase_subst (p : Form S n) : ∀ {m} (σ : Fin n → Term S m),
    erase (substForm σ p) = substForm σ (erase p) := by
  induction p with
  | atom a => exact fun σ => eraseAtom_subst σ a
  | neg p ih => exact fun σ => congrArg Form.neg (ih σ)
  | imp p q ip iq => intro m σ; simp only [substForm, erase, ip σ, iq σ]
  | all p ih => exact fun σ => congrArg Form.all (ih (liftSub σ))
  | future p ih => exact fun σ => congrArg Form.future (ih σ)
  | past p ih => exact fun σ => congrArg Form.past (ih σ)

theorem erase_inst (p : Form S (n+1)) (a : Term S n) :
    erase (inst p a) = inst (erase p) a := erase_subst p _

theorem erase_weak (p : Form S n) : erase (weak p) = weak (erase p) := erase_subst p _

theorem erase_prop (p : BoolForm) (v : Nat → Form S n) :
    erase (substProp v p) = substProp (fun i => erase (v i)) p := by
  induction p with
  | var i => rfl
  | neg p ih => exact congrArg Form.neg ih
  | imp p q ip iq => simp only [substProp, erase, ip, iq]

def cleanAtom : Atom S n → Prop
  | .ex _ | .real _ => False
  | _ => True

def clean : Form S n → Prop
  | .atom a => cleanAtom a
  | .neg p | .all p | .future p | .past p => clean p
  | .imp p q => clean p ∧ clean q

theorem clean_eraseAtom (a : Atom S n) : clean (eraseAtom a) := by
  cases a <;> simp [eraseAtom, clean, cleanAtom]

theorem clean_erase (p : Form S n) : clean (erase p) := by
  induction p with
  | atom a => exact clean_eraseAtom a
  | neg p ih => exact ih
  | imp p q ip iq => exact ⟨ip, iq⟩
  | all p ih => exact ih
  | future p ih => exact ih
  | past p ih => exact ih

theorem erase_fixed (p : Form S n) (hp : clean p) :
    erase p = p := by
  induction p with
  | atom a =>
    cases a with
    | eq a b => rfl
    | ex a => exact False.elim hp
    | real a => exact False.elim hp
    | rel r ts => rfl
  | neg p ih => exact congrArg Form.neg (ih hp)
  | imp p q ip iq => simp only [erase, ip hp.1, iq hp.2]
  | all p ih => exact congrArg Form.all (ih hp)
  | future p ih => exact congrArg Form.future (ih hp)
  | past p ih => exact congrArg Form.past (ih hp)

theorem theorem_weaken {p q : Form S n} (hq : Base S q) : Base S (.imp p q) :=
  Base.mp (Base.taut (.imp (.var 0) (.imp (.var 1) (.var 0)))
    (fun i => if i = 0 then q else p) (fun _ h _ => h)) hq

theorem translate {p : Form S n} (hp : Deriv S p) : Base S (erase p) := by
  induction hp with
  | taut p v h =>
    rw [erase_prop]
    exact Base.taut p _ h
  | inst p a =>
    simp only [erase, erase_inst]
    exact Base.inst _ a
  | dist p q =>
    simp only [erase, erase_weak]
    exact Base.dist _ _
  | refl a => exact Base.refl a
  | replace p a b =>
    simp only [erase, erase_inst]
    exact Base.replace _ _ _
  | rigidF a b => exact Base.rigidF a b
  | rigidH a b => exact Base.rigidH a b
  | neqF a b => exact Base.neqF a b
  | neqH a b => exact Base.neqH a b
  | kF p q => exact Base.kF _ _
  | kH p q => exact Base.kH _ _
  | fourF p => exact Base.fourF _
  | fourH p => exact Base.fourH _
  | tcF p => exact Base.tcF _
  | tcH p => exact Base.tcH _
  | nbP p => exact Base.nbP _
  | nbM p => exact Base.nbM _
  | bfF p => exact Base.bfF _
  | cbfF p => exact Base.cbfF _
  | bfH p => exact Base.bfH _
  | cbfH p => exact Base.cbfH _
  | er1 => exact Base.gen (theorem_weaken (p := .atom (.eq (.var 0) (.var 0))) (Base.refl _))
  | er2 => exact Base.gen (theorem_weaken (p := P (.atom (.eq (.var 0) (.var 0)))) (Base.refl _))
  | mp hp hq ip iq => exact Base.mp ip iq
  | gen hp ih => exact Base.gen ih
  | necF hp ih => exact Base.necF ih
  | necH hp ih => exact Base.necH ih

theorem conservative {p : Form S n} (hp : clean p) (h : Deriv S p) : Base S p := by
  have ht := translate h
  rw [erase_fixed p hp] at ht
  exact ht

/- The closed clean instance is the scope of the source theorem. -/
theorem closed_conservative {p : Form S 0} (hp : clean p)
    (h : Deriv S p) : Base S p := conservative hp h

end ERL.Logic.Conservativity


