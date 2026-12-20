import ERL.Logic.Elimination

/- Phase 0 I-08, ERL I Proposition 8, pp. 18–19. Pure classes only:
   the witness varies R while preserving the entire R-free reduct. -/
namespace ERL.Logic.RealityReduct
open ERL.Logic.Elimination (noR noRAtom)

def withR (M : Model S T D) (r : T → D → Prop) : Model S T D := { M with R := r }

theorem val_withR (M : Model S T D) (r : T → D → Prop)
    (g : Fin n → D) (a : Term S n) : val (withR M r) g a = val M g a := by
  induction a with
  | var i => rfl
  | app f ts ih =>
    change M.fn f _ = M.fn f _
    congr 1
    funext i
    exact ih i

theorem atom_withR (M : Model S T D) (r : T → D → Prop) (t : T)
    (g : Fin n → D) (a : Atom S n) (ha : noRAtom a) :
    atomVal (withR M r) t g a ↔ atomVal M t g a := by
  cases a with
  | eq a b => simp only [atomVal, val_withR]
  | ex a => simp only [atomVal, val_withR]; rfl
  | real a => exact False.elim ha
  | rel f ts => simp only [atomVal, val_withR]; rfl

theorem sat_withR (M : Model S T D) (r : T → D → Prop) (p : Form S n) :
    noR p → ∀ t g, sat (withR M r) t g p ↔ sat M t g p := by
  induction p with
  | atom a => exact fun ha t g => atom_withR M r t g a ha
  | neg p ih => exact fun hp t g => not_congr (ih hp t g)
  | imp p q ip iq => exact fun hp t g => imp_congr (ip hp.1 t g) (iq hp.2 t g)
  | all p ih => exact fun hp t g => forall_congr' (fun d => ih hp t (Fin.cases d g))
  | future p ih => exact fun hp t g => forall_congr' (fun s => imp_congr_right (fun _ => ih hp s g))
  | past p ih => exact fun hp t g => forall_congr' (fun s => imp_congr_right (fun _ => ih hp s g))

theorem reduct_invariance (M : Model S T D) (r₁ r₂ : T → D → Prop)
    (p : Form S n) (hp : noR p) (t : T) (g : Fin n → D) :
    sat (withR M r₁) t g p ↔ sat (withR M r₂) t g p :=
  (sat_withR M r₁ p hp t g).trans (sat_withR M r₂ p hp t g).symm

def base (S : Sig) : Model S Unit (Fin 3) where
  lt := fun _ _ => False
  E := fun _ d => d = 0
  R := fun _ _ => False
  fn := fun _ _ => 0
  rel := fun _ _ _ => False

def rOne : Unit → Fin 3 → Prop := fun _ d => d = 0 ∨ d = 1
def rTwo : Unit → Fin 3 → Prop := fun _ _ => True

theorem pair_classes (S : Sig) :
    LinearCore (withR (base S) rOne) ∧ Strict (withR (base S) rOne) ∧
      LinearCore (withR (base S) rTwo) ∧ Strict (withR (base S) rTwo) := by
  have lin : Linear (withR (base S) rOne) := by
    exact ⟨fun _ h => h, fun h _ => False.elim h, fun a b => Or.inl (Subsingleton.elim a b)⟩
  have lin' : Linear (withR (base S) rTwo) := lin
  have core₁ : Core (withR (base S) rOne) := by
    exact ⟨fun _ _ hd => Or.inl hd, fun _ _ _ h _ => False.elim h⟩
  have core₂ : Core (withR (base S) rTwo) :=
    ⟨fun _ _ _ => True.intro, fun _ _ _ _ _ => True.intro⟩
  exact ⟨⟨inferInstance, inferInstance, lin, core₁⟩,
    ⟨(), 1, Or.inr rfl, by change (1 : Fin 3) ≠ 0; decide⟩,
    ⟨inferInstance, inferInstance, lin', core₂⟩,
    ⟨(), 1, True.intro, by change (1 : Fin 3) ≠ 0; decide⟩⟩

def DefinesR (M : Model S T D) (p : Form S 1) :=
  ∀ t g, sat M t g p ↔ M.R t (g 0)

theorem no_uniform_definition (S : Sig) (K : Model S Unit (Fin 3) → Prop)
    (h₁ : K (withR (base S) rOne)) (h₂ : K (withR (base S) rTwo)) :
    ¬ ∃ p : Form S 1, noR p ∧ ∀ M, K M → DefinesR M p := by
  rintro ⟨p, hp, hd⟩
  let g : Fin 1 → Fin 3 := fun _ => 2
  have ht := (hd _ h₂ () g).2 True.intro
  have hf := (hd _ h₁ () g).1 ((reduct_invariance (base S) rOne rTwo p hp () g).2 ht)
  have : (2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1 := hf
  exact (by decide : ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1)) this

theorem pure_nondefinability (S : Sig) :
    ¬ ∃ p : Form S 1, noR p ∧ ∀ M : Model S Unit (Fin 3), LinearCore M → DefinesR M p :=
  no_uniform_definition S _ (pair_classes S).1 (pair_classes S).2.2.1

theorem strict_nondefinability (S : Sig) :
    ¬ ∃ p : Form S 1, noR p ∧
      ∀ M : Model S Unit (Fin 3), LinearCore M ∧ Strict M → DefinesR M p :=
  no_uniform_definition S _
    ⟨(pair_classes S).1, (pair_classes S).2.1⟩
    ⟨(pair_classes S).2.2.1, (pair_classes S).2.2.2⟩

/- Phase 0 II-08, ERL II Theorem 8, pp. 16–17. The singleton
   linear witnesses also belong to the permissive partial-order classes. -/
theorem linearCore_partialCore (M : Model S T D) (h : LinearCore M) :
    PartialFrame M ∧ Core M :=
  ⟨⟨h.time_nonempty, h.domain_nonempty, linear_partial M h.linear⟩, h.core⟩

theorem partial_nondefinability (S : Sig) :
    ¬ ∃ p : Form S 1, noR p ∧
      ∀ M : Model S Unit (Fin 3), PartialFrame M ∧ Core M → DefinesR M p := by
  apply no_uniform_definition S _
  · exact linearCore_partialCore _ (pair_classes S).1
  · exact linearCore_partialCore _ (pair_classes S).2.2.1

theorem strict_partial_nondefinability (S : Sig) :
    ¬ ∃ p : Form S 1, noR p ∧
      ∀ M : Model S Unit (Fin 3), (PartialFrame M ∧ Core M) ∧ Strict M → DefinesR M p := by
  apply no_uniform_definition S _
  · exact ⟨linearCore_partialCore _ (pair_classes S).1, (pair_classes S).2.1⟩
  · exact ⟨linearCore_partialCore _ (pair_classes S).2.2.1, (pair_classes S).2.2.2⟩

end ERL.Logic.RealityReduct
