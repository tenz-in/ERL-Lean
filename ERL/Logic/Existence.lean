import ERL.Logic.Frames

/- Phase 0 I-07, ERL I Proposition 7, p. 18. The witness permits
   durative occurrence. It does not establish the exactly-once claim. -/
namespace ERL.Logic.Existence

def withE (M : Model S T D) (e : T → D → Prop) : Model S T D := { M with E := e }

def noEAtom : Atom S n → Prop
  | .ex _ => False
  | _ => True

def noE : Form S n → Prop
  | .atom a => noEAtom a
  | .neg p => noE p
  | .imp p q => noE p ∧ noE q
  | .all p => noE p
  | .future p | .past p => noE p

theorem val_withE (M : Model S T D) (e : T → D → Prop) (g : Fin n → D)
    (a : Term S n) : val (withE M e) g a = val M g a := by
  induction a with
  | var i => rfl
  | app f ts ih =>
    change M.fn f _ = M.fn f _
    congr 1
    funext i
    exact ih i

theorem atom_withE (M : Model S T D) (e : T → D → Prop) (t : T)
    (g : Fin n → D) (a : Atom S n) (ha : noEAtom a) :
    atomVal (withE M e) t g a ↔ atomVal M t g a := by
  cases a with
  | eq a b => simp only [atomVal, val_withE]
  | ex a => exact False.elim ha
  | real a => simp only [atomVal, val_withE]; rfl
  | rel r ts => simp only [atomVal, val_withE]; rfl

theorem sat_withE (M : Model S T D) (e : T → D → Prop) (p : Form S n) :
    noE p → ∀ t g, sat (withE M e) t g p ↔ sat M t g p := by
  induction p with
  | atom a => exact fun ha t g => atom_withE M e t g a ha
  | neg p ih => exact fun hp t g => not_congr (ih hp t g)
  | imp p q ip iq => exact fun hp t g => imp_congr (ip hp.1 t g) (iq hp.2 t g)
  | all p ih => exact fun hp t g => forall_congr' (fun d => ih hp t (Fin.cases d g))
  | future p ih => exact fun hp t g => forall_congr' (fun s => imp_congr_right (fun _ => ih hp s g))
  | past p ih => exact fun hp t g => forall_congr' (fun s => imp_congr_right (fun _ => ih hp s g))

def base (S : Sig) : Model S Bool Bool where
  lt := fun s t => s = false ∧ t = true
  E := fun _ _ => False
  R := fun _ _ => True
  fn := fun _ _ => false
  rel := fun _ _ _ => False

def occ (b : Bool) : Bool → Bool → Prop := fun t d => t = false ∨ d = b

theorem classes (S : Sig) (b : Bool) :
    LinearCore (withE (base S) (occ b)) ∧
      Categorical (withE (base S) (occ b)) (fun _ => True) ∧
      Strict (withE (base S) (occ b)) := by
  have hl : Linear (withE (base S) (occ b)) := by
    constructor
    · intro t; cases t <;> simp [withE, base]
    constructor
    · intro a c d h₁ h₂
      exact False.elim (Bool.noConfusion (h₁.2.symm.trans h₂.1))
    · intro a c; cases a <;> cases c <;> simp [withE, base]
  have hc : Core (withE (base S) (occ b)) := ⟨fun _ _ _ => True.intro,
    fun _ _ _ _ _ => True.intro⟩
  have hcat : Categorical (withE (base S) (occ b)) (fun _ => True) := by
    intro t d _
    constructor
    · intro _
      cases t with
      | false => exact Or.inl (Or.inl rfl)
      | true => exact Or.inr ⟨false, ⟨rfl, rfl⟩, Or.inl rfl⟩
    · intro _; trivial
  have hs : Strict (withE (base S) (occ b)) := by
    refine ⟨true, !b, True.intro, ?_⟩
    intro h
    rcases h with h | h
    · cases h
    · cases b <;> cases h
  exact ⟨⟨inferInstance, inferInstance, hl, hc⟩, hcat, hs⟩

theorem no_definition (S : Sig) (p : Form S 1) (hp : noE p) :
    ¬ ((∀ g, sat (withE (base S) (occ false)) true g p ↔ occ false true (g 0)) ∧
       (∀ g, sat (withE (base S) (occ true)) true g p ↔ occ true true (g 0))) := by
  intro h
  let g : Fin 1 → Bool := fun _ => true
  have ht := (h.2 g).2 (Or.inr rfl)
  have hb := (sat_withE (base S) (occ true) p hp true g).1 ht
  have hf := (sat_withE (base S) (occ false) p hp true g).2 hb
  have he := (h.1 g).1 hf
  rcases he with he | he <;> cases he

def DefinesE (M : Model S T D) (p : Form S 1) :=
  ∀ t g, sat M t g p ↔ M.E t (g 0)

/- Any class containing both witnesses admits no uniform E-free definition. -/
theorem no_uniform_definition (S : Sig) (K : Model S Bool Bool → Prop)
    (h₀ : K (withE (base S) (occ false)))
    (h₁ : K (withE (base S) (occ true))) :
    ¬ ∃ p : Form S 1, noE p ∧ ∀ M, K M → DefinesE M p := by
  rintro ⟨p, hp, hd⟩
  apply no_definition S p hp
  exact ⟨hd _ h₀ true, hd _ h₁ true⟩

theorem pure_nondefinability (S : Sig) :
    ¬ ∃ p : Form S 1, noE p ∧ ∀ M : Model S Bool Bool, LinearCore M → DefinesE M p :=
  no_uniform_definition S _ (classes S false).1 (classes S true).1

theorem strict_nondefinability (S : Sig) :
    ¬ ∃ p : Form S 1, noE p ∧
      ∀ M : Model S Bool Bool, LinearCore M ∧ Strict M → DefinesE M p :=
  no_uniform_definition S _
    ⟨(classes S false).1, (classes S false).2.2⟩
    ⟨(classes S true).1, (classes S true).2.2⟩

theorem categorical_nondefinability (S : Sig) :
    ¬ ∃ p : Form S 1, noE p ∧
      ∀ M : Model S Bool Bool,
        LinearCore M ∧ Strict M ∧ Categorical M (fun _ => True) → DefinesE M p :=
  no_uniform_definition S _
    ⟨(classes S false).1, (classes S false).2.2, (classes S false).2.1⟩
    ⟨(classes S true).1, (classes S true).2.2, (classes S true).2.1⟩

end ERL.Logic.Existence
