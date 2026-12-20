import ERL.Logic.Frames

namespace ERL.Logic.Calculus
open ERL.Logic

def weak (p : Form S n) : Form S (n+1) := substForm (fun i => .var i.succ) p
def inst (p : Form S (n+1)) (a : Term S n) : Form S n :=
  substForm (Fin.cases a (fun i => .var i)) p

theorem sat_inst (M : Model S T D) (p : Form S (n+1)) (a : Term S n)
    (t : T) (g : Fin n → D) : sat M t g (inst p a) ↔
      sat M t (Fin.cases (val M g a) g) p := by
  unfold inst
  rw [sat_subst]
  have he : (fun i => val M g (Fin.cases a (fun j => Term.var j) i)) =
      Fin.cases (val M g a) g := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [he]

theorem sat_weak (M : Model S T D) (p : Form S n) (t : T)
    (g : Fin n → D) (d : D) : sat M t (Fin.cases d g) (weak p) ↔ sat M t g p := by
  unfold weak
  rw [sat_subst]
  rfl

/- Propositional skeletons permit substitution of arbitrary tense formulas. -/
inductive BoolForm where
  | var : Nat → BoolForm
  | neg : BoolForm → BoolForm
  | imp : BoolForm → BoolForm → BoolForm

def eval (v : Nat → Prop) : BoolForm → Prop
  | .var i => v i
  | .neg p => ¬ eval v p
  | .imp p q => eval v p → eval v q

def substProp (v : Nat → Form S n) : BoolForm → Form S n
  | .var i => v i
  | .neg p => .neg (substProp v p)
  | .imp p q => .imp (substProp v p) (substProp v q)

theorem eval_subst (M : Model S T D) (t : T) (g : Fin n → D)
    (v : Nat → Form S n) (p : BoolForm) :
    sat M t g (substProp v p) ↔ eval (fun i => sat M t g (v i)) p := by
  induction p with
  | var i => rfl
  | neg p ih => exact not_congr ih
  | imp p q ih iq => exact imp_congr ih iq

/- The theorem-only Hilbert system of I pp.10–12. A context is a finite
   list of free variables. Substitution is intrinsically capture avoiding. -/
inductive Deriv (S : Sig) : {n : Nat} → Form S n → Prop where
  | taut {n} (p : BoolForm) (v : Nat → Form S n)
      (h : ∀ w : Nat → Prop, eval w p) : Deriv S (substProp v p)
  | inst {n} (p : Form S (n+1)) (a : Term S n) : Deriv S (.imp (.all p) (ERL.Logic.Calculus.inst p a))
  | dist {n} (p : Form S n) (q : Form S (n+1)) :
      Deriv S (.imp (.all (.imp (weak p) q)) (.imp p (.all q)))
  | refl {n} (a : Term S n) : Deriv S (.atom (.eq a a))
  | replace {n} (p : Form S (n+1)) (a b : Term S n) :
      Deriv S (.imp (.atom (.eq a b)) (.imp (inst p a) (inst p b)))
  | rigidF {n} (a b : Term S n) : Deriv S (.imp (.atom (.eq a b)) (.future (.atom (.eq a b))))
  | rigidH {n} (a b : Term S n) : Deriv S (.imp (.atom (.eq a b)) (.past (.atom (.eq a b))))
  | neqF {n} (a b : Term S n) : Deriv S (.imp (.neg (.atom (.eq a b))) (.future (.neg (.atom (.eq a b)))))
  | neqH {n} (a b : Term S n) : Deriv S (.imp (.neg (.atom (.eq a b))) (.past (.neg (.atom (.eq a b)))))
  | kF {n} (p q : Form S n) : Deriv S (.imp (.future (.imp p q)) (.imp (.future p) (.future q)))
  | kH {n} (p q : Form S n) : Deriv S (.imp (.past (.imp p q)) (.imp (.past p) (.past q)))
  | fourF {n} (p : Form S n) : Deriv S (.imp (.future p) (.future (.future p)))
  | fourH {n} (p : Form S n) : Deriv S (.imp (.past p) (.past (.past p)))
  | tcF {n} (p : Form S n) : Deriv S (.imp p (.future (P p)))
  | tcH {n} (p : Form S n) : Deriv S (.imp p (.past (F p)))
  | nbP {n} (p : Form S n) : Deriv S (.imp (P (F p)) (disj (P p) (disj p (F p))))
  | nbM {n} (p : Form S n) : Deriv S (.imp (F (P p)) (disj (F p) (disj p (P p))))
  | bfF {n} (p : Form S (n+1)) : Deriv S (.imp (.all (.future p)) (.future (.all p)))
  | cbfF {n} (p : Form S (n+1)) : Deriv S (.imp (.future (.all p)) (.all (.future p)))
  | bfH {n} (p : Form S (n+1)) : Deriv S (.imp (.all (.past p)) (.past (.all p)))
  | cbfH {n} (p : Form S (n+1)) : Deriv S (.imp (.past (.all p)) (.all (.past p)))
  | er1 : Deriv S (.all (.imp (.atom (.ex (.var 0))) (.atom (.real (.var 0)))))
  | er2 : Deriv S (.all (.imp (P (.atom (.ex (.var 0)))) (.atom (.real (.var 0)))))
  | mp {n} {p q : Form S n} : Deriv S (.imp p q) → Deriv S p → Deriv S q
  | gen {n} {p : Form S (n+1)} : Deriv S p → Deriv S (.all p)
  | necF {n} {p : Form S n} : Deriv S p → Deriv S (.future p)
  | necH {n} {p : Form S n} : Deriv S p → Deriv S (.past p)

theorem satP (M : Model S T D) (p : Form S n) (t : T) (g : Fin n → D) :
    sat M t g (P p) ↔ ∃ s, M.lt s t ∧ sat M s g p := by
  classical
  simp [P, sat]
theorem satF (M : Model S T D) (p : Form S n) (t : T) (g : Fin n → D) :
    sat M t g (F p) ↔ ∃ s, M.lt t s ∧ sat M s g p := by
  classical
  simp [F, sat]
theorem satOr (M : Model S T D) (p q : Form S n) (t : T) (g : Fin n → D) :
    sat M t g (disj p q) ↔ sat M t g p ∨ sat M t g q := by
  classical
  change (¬ sat M t g p → sat M t g q) ↔ _
  constructor
  · intro h
    by_cases hp : sat M t g p
    · exact Or.inl hp
    · exact Or.inr (h hp)
  · intro h hn
    exact h.elim (fun hp => False.elim (hn hp)) id

/- Soundness is proved below for each schema and rule. The calculus has no
   local assumptions. Generalization and necessitation act on theorems. -/
theorem sound (M : Model S T D) (hl : Linear M) (hc : Core M)
    {n} {p : Form S n} (hp : Deriv S p) : ∀ t g, sat M t g p := by
  classical
  induction hp with
  | taut p v h => exact fun t g => (eval_subst M t g v p).2 (h _)
  | inst p a => exact fun t g h => (sat_inst M p a t g).2 (h _)
  | dist p q =>
    intro t g h hp d
    exact h d ((sat_weak M p t g d).2 hp)
  | refl a => exact fun _ _ => rfl
  | replace p a b =>
    intro t g he hp
    change val M g a = val M g b at he
    apply (sat_inst M p b t g).2
    rw [← he]
    exact (sat_inst M p a t g).1 hp
  | rigidF a b => exact fun _ _ he _ _ => he
  | rigidH a b => exact fun _ _ he _ _ => he
  | neqF a b => exact fun _ _ he _ _ => he
  | neqH a b => exact fun _ _ he _ _ => he
  | kF p q => exact fun _ _ h hp s hs => h s hs (hp s hs)
  | kH p q => exact fun _ _ h hp s hs => h s hs (hp s hs)
  | fourF p => exact fun _ _ h s hs u hu => h u (hl.2.1 hs hu)
  | fourH p => exact fun _ _ h s hs u hu => h u (hl.2.1 hu hs)
  | tcF p =>
    intro t g hp s hs
    change ¬ (∀ u, M.lt u s → ¬ sat M u g p)
    exact fun h => h t hs hp
  | tcH p =>
    intro t g hp s hs
    change ¬ (∀ u, M.lt s u → ¬ sat M u g p)
    exact fun h => h t hs hp
  | nbP p =>
    intro t g h
    rw [satP] at h
    rw [satOr, satOr, satP, satF]
    obtain ⟨s, hs, hf⟩ := h
    obtain ⟨u, hu, hp⟩ := (satF M p s g).1 hf
    rcases hl.2.2 u t with he | hlt | hgt
    · exact Or.inr (Or.inl (he ▸ hp))
    · exact Or.inl ⟨u, hlt, hp⟩
    · exact Or.inr (Or.inr ⟨u, hgt, hp⟩)
  | nbM p =>
    intro t g h
    rw [satF] at h
    rw [satOr, satOr, satF, satP]
    obtain ⟨s, hs, hf⟩ := h
    obtain ⟨u, hu, hp⟩ := (satP M p s g).1 hf
    rcases hl.2.2 u t with he | hlt | hgt
    · exact Or.inr (Or.inl (he ▸ hp))
    · exact Or.inr (Or.inr ⟨u, hlt, hp⟩)
    · exact Or.inl ⟨u, hgt, hp⟩
  | bfF p => exact fun _ _ h s hs d => h d s hs
  | cbfF p => exact fun _ _ h d s hs => h s hs d
  | bfH p => exact fun _ _ h s hs d => h d s hs
  | cbfH p => exact fun _ _ h d s hs => h s hs d
  | er1 => exact fun t g d he => hc.1 t d he
  | er2 =>
    intro t g d hp
    change ¬ (∀ s, M.lt s t → ¬ M.E s d) at hp
    change M.R t d
    by_cases hr : M.R t d
    · exact hr
    · exact False.elim (hp (fun s hs he => hr (hc.2 s t d hs he)))
  | mp _ _ ih₁ ih₂ => exact fun t g => ih₁ t g (ih₂ t g)
  | gen _ ih => exact fun t g d => ih t (Fin.cases d g)
  | necF _ ih => exact fun _ g s _ => ih s g
  | necH _ ih => exact fun _ g s _ => ih s g

end ERL.Logic.Calculus
