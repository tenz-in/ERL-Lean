import ERL.Logic.Syntax

/- Constant-domain semantics and substitution. -/
namespace ERL.Logic

universe u v w z

structure Model (S : Sig) (T : Type w) (D : Type z) where
  lt : T → T → Prop
  E : T → D → Prop
  R : T → D → Prop
  fn : {k : Nat} → S.fn k → (Fin k → D) → D
  rel : {k : Nat} → S.rel k → T → (Fin k → D) → Prop

def val (M : Model S T D) (g : Fin n → D) : Term S n → D
  | .var i => g i
  | .app f ts => M.fn f (fun i => val M g (ts i))

def atomVal (M : Model S T D) (t : T) (g : Fin n → D) : Atom S n → Prop
  | .eq a b => val M g a = val M g b
  | .ex a => M.E t (val M g a)
  | .real a => M.R t (val M g a)
  | .rel r ts => M.rel r t (fun i => val M g (ts i))

def sat (M : Model S T D) (t : T) (g : Fin n → D) : Form S n → Prop
  | .atom a => atomVal M t g a
  | .neg p => ¬ sat M t g p
  | .imp p q => sat M t g p → sat M t g q
  | .all p => ∀ d, sat M t (Fin.cases d g) p
  | .future p => ∀ s, M.lt t s → sat M s g p
  | .past p => ∀ s, M.lt s t → sat M s g p

theorem val_rename (M : Model S T D) (g : Fin m → D) (r : Fin n → Fin m)
    (a : Term S n) : val M g (rename r a) = val M (g ∘ r) a := by
  induction a with
  | var i => rfl
  | app f ts ih =>
    change M.fn f _ = M.fn f _
    congr 1
    funext i
    exact ih i

theorem val_subst (M : Model S T D) (g : Fin m → D) (σ : Fin n → Term S m)
    (a : Term S n) : val M g (substTerm σ a) = val M (fun i => val M g (σ i)) a := by
  induction a with
  | var i => rfl
  | app f ts ih =>
    change M.fn f _ = M.fn f _
    congr 1
    funext i
    exact ih i

theorem val_lift (M : Model S T D) (g : Fin m → D) (d : D)
    (σ : Fin n → Term S m) :
    (fun i => val M (Fin.cases d g) (liftSub σ i)) =
      (Fin.cases d (fun i => val M g (σ i))) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change val M (Fin.cases d g) (rename Fin.succ (σ j)) = _
    rw [val_rename]
    rfl

theorem atom_subst (M : Model S T D) (t : T) (g : Fin m → D)
    (σ : Fin n → Term S m) (a : Atom S n) :
    atomVal M t g (substAtom σ a) ↔ atomVal M t (fun i => val M g (σ i)) a := by
  cases a with
  | eq a b => simp only [substAtom, atomVal, val_subst]
  | ex a => simp only [substAtom, atomVal, val_subst]
  | real a => simp only [substAtom, atomVal, val_subst]
  | rel r ts =>
    simp only [substAtom, atomVal, val_subst]

theorem sat_subst (M : Model S T D) {n} (p : Form S n) :
    ∀ {m} (σ : Fin n → Term S m) (t : T) (g : Fin m → D),
      sat M t g (substForm σ p) ↔ sat M t (fun i => val M g (σ i)) p := by
  induction p with
  | atom a => exact fun σ t g => atom_subst M t g σ a
  | neg p ih => exact fun σ t g => not_congr (ih σ t g)
  | imp p q ip iq => exact fun σ t g => imp_congr (ip σ t g) (iq σ t g)
  | all p ih =>
    intro m σ t g
    change (∀ d, sat M t (Fin.cases d g) (substForm (liftSub σ) p)) ↔ _
    constructor
    · intro h d
      have hd := (ih (liftSub σ) t (Fin.cases d g)).1 (h d)
      rw [val_lift] at hd
      exact hd
    · intro h d
      apply (ih (liftSub σ) t (Fin.cases d g)).2
      rw [val_lift]
      exact h d
  | future p ih =>
    intro m σ t g
    exact forall_congr' (fun s => imp_congr_right (fun _ => ih σ s g))
  | past p ih =>
    intro m σ t g
    exact forall_congr' (fun s => imp_congr_right (fun _ => ih σ s g))

/- Z relates finite assignments to the displayed free-variable context. -/
structure Bisim (M : Model S T D) (N : Model S T' D') where
  Z : {n : Nat} → T → (Fin n → D) → T' → (Fin n → D') → Prop
  atoms : ∀ {n t g t' g'}, Z (n := n) t g t' g' →
    ∀ a : Atom S n, atomVal M t g a ↔ atomVal N t' g' a
  forthF : ∀ {n t g t' g' s}, Z (n := n) t g t' g' → M.lt t s →
    ∃ s', N.lt t' s' ∧ Z s g s' g'
  backF : ∀ {n t g t' g' s'}, Z (n := n) t g t' g' → N.lt t' s' →
    ∃ s, M.lt t s ∧ Z s g s' g'
  forthP : ∀ {n t g t' g' s}, Z (n := n) t g t' g' → M.lt s t →
    ∃ s', N.lt s' t' ∧ Z s g s' g'
  backP : ∀ {n t g t' g' s'}, Z (n := n) t g t' g' → N.lt s' t' →
    ∃ s, M.lt s t ∧ Z s g s' g'
  forthD : ∀ {n t g t' g'} (d : D), Z (n := n) t g t' g' →
    ∃ d', Z t (Fin.cases d g) t' (Fin.cases d' g')
  backD : ∀ {n t g t' g'} (d' : D'), Z (n := n) t g t' g' →
    ∃ d, Z t (Fin.cases d g) t' (Fin.cases d' g')

theorem invariance {M : Model S T D} {N : Model S T' D'} (b : Bisim M N)
    {n} (p : Form S n) : ∀ t g t' g', b.Z t g t' g' →
      (sat M t g p ↔ sat N t' g' p) := by
  induction p with
  | atom a => exact fun _ _ _ _ h => b.atoms h a
  | neg p ih => exact fun t g t' g' h => not_congr (ih t g t' g' h)
  | imp p q ip iq => exact fun t g t' g' h => imp_congr (ip t g t' g' h) (iq t g t' g' h)
  | all p ih =>
    intro t g t' g' h
    constructor
    · intro hp d'
      obtain ⟨d, hd⟩ := b.backD d' h
      exact (ih _ _ _ _ hd).1 (hp d)
    · intro hp d
      obtain ⟨d', hd⟩ := b.forthD d h
      exact (ih _ _ _ _ hd).2 (hp d')
  | future p ih =>
    intro t g t' g' h
    constructor
    · intro hp s' hs'
      obtain ⟨s, hs, hz⟩ := b.backF h hs'
      exact (ih _ _ _ _ hz).1 (hp s hs)
    · intro hp s hs
      obtain ⟨s', hs', hz⟩ := b.forthF h hs
      exact (ih _ _ _ _ hz).2 (hp s' hs')
  | past p ih =>
    intro t g t' g' h
    constructor
    · intro hp s' hs'
      obtain ⟨s, hs, hz⟩ := b.backP h hs'
      exact (ih _ _ _ _ hz).1 (hp s hs)
    · intro hp s hs
      obtain ⟨s', hs', hz⟩ := b.forthP h hs
      exact (ih _ _ _ _ hz).2 (hp s' hs')

theorem barcan (M : Model S T D) (t : T) (g : Fin n → D) (p : Form S (n+1)) :
    sat M t g (.imp (.all (.future p)) (.future (.all p))) := by
  intro h s hs d
  exact h d s hs


theorem sat_P (M : Model S T D) (p : Form S n) (t : T) (g : Fin n → D) :
    sat M t g (P p) ↔ ∃ s, M.lt s t ∧ sat M s g p := by
  classical
  simp [P, sat]

theorem sat_F (M : Model S T D) (p : Form S n) (t : T) (g : Fin n → D) :
    sat M t g (F p) ↔ ∃ s, M.lt t s ∧ sat M s g p := by
  classical
  simp [F, sat]

theorem sat_conj (M : Model S T D) (p q : Form S n) (t : T) (g : Fin n → D) :
    sat M t g (conj p q) ↔ sat M t g p ∧ sat M t g q := by
  classical
  simp [conj, sat]

theorem sat_exists (M : Model S T D) (p : Form S (n+1)) (t : T) (g : Fin n → D) :
    sat M t g (existsF p) ↔ ∃ d, sat M t (Fin.cases d g) p := by
  classical
  simp [existsF, sat]

theorem sat_disj (M : Model S T D) (p q : Form S n) (t : T) (g : Fin n → D) :
    sat M t g (disj p q) ↔ sat M t g p ∨ sat M t g q := by
  classical
  change (¬ sat M t g p → sat M t g q) ↔ _
  by_cases hp : sat M t g p <;> simp [hp]

theorem sat_iffF (M : Model S T D) (p q : Form S n) (t : T) (g : Fin n → D) :
    sat M t g (iffF p q) ↔ (sat M t g p ↔ sat M t g q) := by
  unfold iffF
  rw [sat_conj]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem sat_allE (M : Model S T D) (p : Form S (n+1)) (t : T) (g : Fin n → D) :
    sat M t g (allE p) ↔ ∀ d, M.E t d → sat M t (Fin.cases d g) p := Iff.rfl

theorem sat_allR (M : Model S T D) (p : Form S (n+1)) (t : T) (g : Fin n → D) :
    sat M t g (allR p) ↔ ∀ d, M.R t d → sat M t (Fin.cases d g) p := Iff.rfl

theorem sat_existsE (M : Model S T D) (p : Form S (n+1)) (t : T) (g : Fin n → D) :
    sat M t g (existsE p) ↔ ∃ d, M.E t d ∧ sat M t (Fin.cases d g) p := by
  unfold existsE
  rw [sat_exists]
  simp only [sat_conj]
  rfl

theorem sat_existsR (M : Model S T D) (p : Form S (n+1)) (t : T) (g : Fin n → D) :
    sat M t g (existsR p) ↔ ∃ d, M.R t d ∧ sat M t (Fin.cases d g) p := by
  unfold existsR
  rw [sat_exists]
  simp only [sat_conj]
  rfl

end ERL.Logic
