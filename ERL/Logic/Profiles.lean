import ERL.Logic.Frames

/- Comparative frame profiles from II pp.7–16. The interpretation of E is
   fixed per comparison. Strictness is an additional existential condition. -/
namespace ERL.Logic.Profiles

def Identified (M : Model S T D) := ∀ t d, M.R t d ↔ M.E t d
def MaximalE (M : Model S T D) := ∀ t d, M.E t d
def MaximalR (M : Model S T D) := ∀ t d, M.R t d
def Cumulative (M : Model S T D) :=
  ∀ s t d, M.lt s t → M.E s d → M.E t d
def OccurrenceInventory (M : Model S T D) := ∀ t d, M.R t d ↔ inventory M t d
def GrowingBlock (M : Model S T D) := Identified M ∧ Cumulative M
def GrowingBlockOccurrence (M : Model S T D) := OccurrenceInventory M
def VaryingE (M : Model S T D) := ∃ s t, M.E s ≠ M.E t
def Growth (M : Model S T D) := ∃ s t, M.lt s t ∧
  (∀ d, M.E s d → M.E t d) ∧ ∃ d, M.E t d ∧ ¬ M.E s d
def EternalD (M : Model S T D) := MaximalE M ∧ MaximalR M
def EternalR (M : Model S T D) := MaximalR M

/- Phase 0 II-01, ERL II Theorem 1, p. 11. The tiers are fixed
   by the enriched frame. Pres-Var is independent of identification. -/
def presSentence (S : Sig) : Form S 0 :=
  .all (iffF (.atom (.real (.var 0))) (.atom (.ex (.var 0))))

theorem pres_valid (M : Model S T D) :
    (∀ t g, sat M t g (presSentence S)) ↔ Identified M := by
  constructor
  · intro h t d
    have hh : sat M t (Fin.cases d Fin.elim0)
        (iffF (.atom (.real (.var 0))) (.atom (.ex (.var 0)))) := h t Fin.elim0 d
    rw [sat_iffF] at hh
    exact hh
  · intro h t g d
    change sat M t (Fin.cases d g)
      (iffF (.atom (.real (.var 0))) (.atom (.ex (.var 0))))
    rw [sat_iffF]
    exact h t d

theorem identification_correspondence (M : Model S T D) :
    (∀ t, M.R t = M.E t) ↔ ∀ t g, sat M t g (presSentence S) := by
  rw [pres_valid]
  constructor
  · intro h t d
    rw [h t]
  · intro h t
    funext d
    exact propext (h t d)

/- Phase 0 II-02, ERL II Theorem 2, p. 11. Eter-D and Eter-R
   are distinct profiles. Only the former constrains E. -/
def eterDSentence (S : Sig) : Form S 0 :=
  conj (.all (.atom (.ex (.var 0)))) (.all (.atom (.real (.var 0))))

def eterRSentence (S : Sig) : Form S 0 := .all (.atom (.real (.var 0)))

theorem eterD_valid (M : Model S T D) :
    (∀ t g, sat M t g (eterDSentence S)) ↔ EternalD M := by
  constructor
  · intro h
    constructor
    · intro t d
      have hh := (sat_conj M _ _ t Fin.elim0).1 (h t Fin.elim0)
      exact hh.1 d
    · intro t d
      have hh := (sat_conj M _ _ t Fin.elim0).1 (h t Fin.elim0)
      exact hh.2 d
  · intro h t g
    apply (sat_conj M _ _ t g).2
    exact ⟨h.1 t, h.2 t⟩

theorem eterR_valid (M : Model S T D) :
    (∀ t g, sat M t g (eterRSentence S)) ↔ EternalR M :=
  ⟨fun h t d => h t Fin.elim0 d, fun h t _ d => h t d⟩

/- Phase 0 II-03, ERL II Theorem 3, p. 12. GB-tier uses
   identification and monotonicity. Strict growth is additional. -/
def gbMonoSentence (S : Sig) : Form S 0 :=
  .all (.imp (P (.atom (.ex (.var 0)))) (.atom (.ex (.var 0))))

def gbSentence (S : Sig) : Form S 0 :=
  conj (gbMonoSentence S) (presSentence S)

theorem gbMono_valid (M : Model S T D) :
    (∀ t g, sat M t g (gbMonoSentence S)) ↔ Cumulative M := by
  constructor
  · intro h s t d hs he
    apply h t Fin.elim0 d
    rw [sat_P]
    exact ⟨s, hs, he⟩
  · intro h t g d hp
    obtain ⟨s, hs, he⟩ := (sat_P M (.atom (.ex (.var 0))) t (Fin.cases d g)).1 hp
    exact h s t d hs he

theorem gb_valid (M : Model S T D) :
    (∀ t g, sat M t g (gbSentence S)) ↔ GrowingBlock M := by
  constructor
  · intro h
    refine ⟨(pres_valid M).1 ?_, (gbMono_valid M).1 ?_⟩
    · intro t g
      exact ((sat_conj M _ _ t g).1 (h t g)).2
    · intro t g
      exact ((sat_conj M _ _ t g).1 (h t g)).1
  · intro h t g
    apply (sat_conj M _ _ t g).2
    exact ⟨(gbMono_valid M).2 h.2 t g, (pres_valid M).2 h.1 t g⟩

/- Phase 0 II-04, ERL II Theorem 4, p. 13. Strictness is
   satisfiability somewhere, including on partial orders. -/
def er1Sentence (S : Sig) : Form S 0 :=
  .all (.imp (.atom (.ex (.var 0))) (.atom (.real (.var 0))))

def er2Sentence (S : Sig) : Form S 0 :=
  .all (.imp (P (.atom (.ex (.var 0)))) (.atom (.real (.var 0))))

def chiSentence (S : Sig) : Form S 0 :=
  existsF (conj (.atom (.real (.var 0))) (.neg (.atom (.ex (.var 0)))))

theorem er_valid (M : Model S T D) :
    ((∀ t g, sat M t g (er1Sentence S)) ∧
      (∀ t g, sat M t g (er2Sentence S))) ↔ Core M := by
  constructor
  · intro h
    constructor
    · exact fun t d he => h.1 t Fin.elim0 d he
    · intro s t d hs he
      apply h.2 t Fin.elim0 d
      rw [sat_P]
      exact ⟨s, hs, he⟩
  · intro h
    constructor
    · exact fun t _ d he => h.1 t d he
    · intro t g d hp
      obtain ⟨s, hs, he⟩ := (sat_P M (.atom (.ex (.var 0))) t (Fin.cases d g)).1 hp
      exact h.2 s t d hs he

theorem chi_somewhere (M : Model S T D) :
    (∃ t, sat M t Fin.elim0 (chiSentence S)) ↔ Strict M := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨d, hd⟩ := (sat_exists M _ t Fin.elim0).1 ht
    have hh := (sat_conj M _ _ t (Fin.cases d Fin.elim0)).1 hd
    exact ⟨t, d, hh.1, hh.2⟩
  · rintro ⟨t, d, hr, he⟩
    refine ⟨t, (sat_exists M _ t Fin.elim0).2 ⟨d, ?_⟩⟩
    change sat M t (Fin.cases d Fin.elim0)
      (conj (.atom (.real (.var 0))) (.neg (.atom (.ex (.var 0)))))
    rw [sat_conj]
    exact ⟨hr, he⟩

theorem strict_er_valid (M : Model S T D) :
    (((∀ t g, sat M t g (er1Sentence S)) ∧
      (∀ t g, sat M t g (er2Sentence S))) ∧
      (∃ t, sat M t Fin.elim0 (chiSentence S))) ↔ Core M ∧ Strict M :=
  and_congr (er_valid M) (chi_somewhere M)

theorem categorical_guarded (M : Model S T D) (token : D → Prop) :
    (∀ t (g : Fin 1 → D), token (g 0) →
      sat M t g (iffF (.atom (.real (.var 0)))
        (disj (.atom (.ex (.var 0))) (P (.atom (.ex (.var 0))))))) ↔
      Categorical M token := by
  constructor
  · intro h t d hd
    have hh := h t (fun _ => d) hd
    rw [sat_iffF, sat_disj, sat_P] at hh
    exact hh
  · intro h t g hg
    exact categorical_formula M token h t g hg

/- Phase 0 II-05, ERL II Proposition 5, p. 14. The two individuals
   are tokens. false occurs at 0; true occurs at 1 and 2. -/
def strictWitness (S : Sig) : Model S (Fin 3) Bool where
  lt := (· < ·)
  E := fun t d => if t = 0 then d = false else d = true
  R := fun t d => if t = 0 then d = false else True
  fn := fun _ _ => false
  rel := fun _ _ _ => False

theorem strictWitness_closure (S : Sig) (t : Fin 3) (d : Bool) :
    (strictWitness S).R t d ↔ inventory (strictWitness S) t d := by
  by_cases ht : t = 0
  · subst t
    simp [strictWitness, inventory]
  · have hpos : (0 : Fin 3) < t := Nat.pos_of_ne_zero (fun h => ht (Fin.ext h))
    cases d with
    | false =>
      constructor
      · intro _
        exact Or.inr ⟨0, hpos, by simp [strictWitness]⟩
      · intro _
        simp [strictWitness, ht]
    | true => simp [strictWitness, inventory, ht]

theorem strict_categorical_witness (S : Sig) :
    LinearCore (strictWitness S) ∧
      Categorical (strictWitness S) (fun _ => True) ∧
      Strict (strictWitness S) ∧ ¬ Identified (strictWitness S) := by
  have hc : Core (strictWitness S) :=
    (core_iff_inventory _).2 (fun t d hd => (strictWitness_closure S t d).2 hd)
  have hl : Linear (strictWitness S) := by
    refine ⟨fun t => ?_, fun hab hbc => ?_, fun a b => ?_⟩
    · exact Nat.lt_irrefl _
    · exact Nat.lt_trans hab hbc
    · change a = b ∨ a < b ∨ b < a
      omega
  have hs : Strict (strictWitness S) := by
    exact ⟨1, false, by simp [strictWitness], by simp [strictWitness]⟩
  exact ⟨⟨inferInstance, inferInstance, hl, hc⟩,
    fun t d _ => strictWitness_closure S t d, hs,
    fun hi => by
      obtain ⟨t, d, hr, he⟩ := hs
      exact he ((hi t d).1 hr)⟩

theorem identified_not_strict (M : Model S T D) (h : Identified M) : ¬ Strict M := by
  rintro ⟨t, d, hr, he⟩
  exact he ((h t d).1 hr)

theorem maximalE_not_strict (M : Model S T D) (h : MaximalE M) : ¬ Strict M := by
  rintro ⟨t, d, _, he⟩
  exact he (h t d)

/- Phase 0 II-06, ERL II Proposition 6, p. 15. Eter-D and
   Eter-R are separate fixed-tier profiles. -/
def overlapWitness (S : Sig) : Model S (Fin 2) Bool where
  lt := (· < ·)
  E := fun t d => t = 0 ∨ d = true
  R := fun _ _ => True
  fn := fun _ _ => false
  rel := fun _ _ _ => False

theorem overlapWitness_closure (S : Sig) (t : Fin 2) (d : Bool) :
    (overlapWitness S).R t d ↔ inventory (overlapWitness S) t d := by
  constructor
  · intro _
    by_cases ht : t = 0
    · exact Or.inl (Or.inl ht)
    · have hp : (0 : Fin 2) < t := Nat.pos_of_ne_zero (fun h => ht (Fin.ext h))
      exact Or.inr ⟨0, hp, Or.inl rfl⟩
  · intro _
    trivial

theorem strict_eternalD_disjoint (M : Model S T D) (hs : Strict M) : ¬ EternalD M :=
  fun h => maximalE_not_strict M h.1 hs

theorem strictWitness_not_eternal (S : Sig) :
    ¬ EternalD (strictWitness S) ∧ ¬ EternalR (strictWitness S) := by
  constructor
  · intro h
    have he := h.1 1 false
    simp [strictWitness] at he
  · intro h
    have hr := h 0 true
    simp [strictWitness] at hr

theorem strict_eternalR_overlap (S : Sig) :
    LinearCore (overlapWitness S) ∧ Strict (overlapWitness S) ∧
      Categorical (overlapWitness S) (fun _ => True) ∧ EternalR (overlapWitness S) := by
  have hc : Core (overlapWitness S) :=
    (core_iff_inventory _).2 (fun t d hd => (overlapWitness_closure S t d).2 hd)
  have hl : Linear (overlapWitness S) := by
    refine ⟨fun t => ?_, fun hab hbc => ?_, fun a b => ?_⟩
    · exact Nat.lt_irrefl _
    · exact Nat.lt_trans hab hbc
    · change a = b ∨ a < b ∨ b < a
      omega
  exact ⟨⟨inferInstance, inferInstance, hl, hc⟩,
    ⟨1, false, True.intro, by simp [overlapWitness]⟩,
    fun t d _ => overlapWitness_closure S t d, fun _ _ => True.intro⟩

theorem growingBlockOccurrence_core (M : Model S T D)
    (h : GrowingBlockOccurrence M) : Core M :=
  (core_iff_inventory M).2 (fun t d hd => (h t d).2 hd)

theorem growingBlockOccurrence_monotone (M : Model S T D)
    (trans : ∀ {a b c}, M.lt a b → M.lt b c → M.lt a c)
    (h : GrowingBlockOccurrence M) {s t : T} {d : D}
    (hst : M.lt s t) (hd : M.R s d) : M.R t d :=
  (h t d).2 (inventory_monotone M trans hst ((h s d).1 hd))

/- Phase 0 II-07, ERL II Proposition 7, pp. 15–16. E is shared
   between the profiles and every domain member is a token. -/
theorem categorical_occurrence_iff (M : Model S T D) :
    Categorical M (fun _ => True) ↔ GrowingBlockOccurrence M :=
  ⟨fun h t d => h t d True.intro, fun h t d _ => h t d⟩

theorem strict_occurrence_iff (M : Model S T D) (h : GrowingBlockOccurrence M) :
    Strict M ↔ ∃ t d, (∃ s, M.lt s t ∧ M.E s d) ∧ ¬ M.E t d := by
  constructor
  · rintro ⟨t, d, hr, hn⟩
    rcases (h t d).1 hr with he | hp
    · exact False.elim (hn he)
    · exact ⟨t, d, hp, hn⟩
  · rintro ⟨t, d, hp, hn⟩
    exact ⟨t, d, (h t d).2 (Or.inr hp), hn⟩

theorem strict_occurrence_not_growingBlock (M : Model S T D) (h : Strict M) :
    ¬ GrowingBlock M :=
  fun hg => identified_not_strict M hg.1 h

end ERL.Logic.Profiles
