import ERL.Logic.Frames

/- Conditional constructions of III pp.5–7 and 9–11. A slicing or realized
   outcome is supplied as data. No physical dynamics is postulated here. -/
namespace ERL.Physics
open ERL.Logic

def sliced (M : Model S T X) (label : X → T) : Model S T X :=
  { M with E := fun t x => label x = t
           R := fun t x => ∃ s, (s = t ∨ M.lt s t) ∧ label x = s }

theorem sliced_categorical (M : Model S T X) (label : X → T) :
    Categorical (sliced M label) (fun _ => True) := by
  intro t x _
  constructor
  · rintro ⟨s, hst, hx⟩
    rcases hst with he | hs
    · exact Or.inl (hx.trans he)
    · exact Or.inr ⟨s, hs, hx⟩
  · intro h
    rcases h with he | ⟨s, hs, he⟩
    · exact ⟨t, Or.inl rfl, he⟩
    · exact ⟨s, Or.inr hs, he⟩

theorem sliced_core (M : Model S T X) (label : X → T) : Core (sliced M label) :=
  (core_iff_inventory _).2 (fun t x hx =>
    (sliced_categorical M label t x True.intro).2 hx)

/- Phase 0 III-01, ERL III Proposition 1, p. 6. Strictness at a
   label requires an earlier occupied leaf. Irreflexivity separates it
   from the current leaf. The flat real slicing supplies these premises. -/
theorem sliced_strict_at_iff (M : Model S T X) (label : X → T)
    (irr : ∀ t, ¬ M.lt t t) (t : T) :
    (∃ x, (sliced M label).R t x ∧ ¬ (sliced M label).E t x) ↔
      ∃ x, M.lt (label x) t := by
  constructor
  · rintro ⟨x, ⟨s, hs, hx⟩, hn⟩
    rcases hs with he | hl
    · exact False.elim (hn (hx.trans he))
    · exact ⟨x, hx ▸ hl⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ⟨label x, Or.inr hx, rfl⟩, ?_⟩
    intro he
    exact irr t (he ▸ hx)

/- Transport of the label is conditional on a left inverse. -/
theorem label_transport (label : X → T) (f : X → Y) (g : Y → X)
    (inverse : ∀ x, g (f x) = x) (x : X) (t : T) :
    (label (g (f x)) = t) ↔ (label x = t) := by rw [inverse]

/- III-02 transports both tiers with the foliation. This lemma covers
   the set images under an invertible map, independently of field equations. -/
theorem sliced_transport (M : Model S T X) (label : X → T) (f : X → Y) (g : Y → X)
    (left : ∀ x, g (f x) = x) (right : ∀ y, f (g y) = y) (t : T) (y : Y) :
    ((sliced M label).E t (g y) ↔ ∃ x, f x = y ∧ (sliced M label).E t x) ∧
    ((sliced M label).R t (g y) ↔ ∃ x, f x = y ∧ (sliced M label).R t x) := by
  have transport (p : T → Prop) :
      p (label (g y)) ↔ ∃ x, f x = y ∧ p (label x) := by
    constructor
    · intro h
      exact ⟨g y, right y, h⟩
    · rintro ⟨x, hx, hp⟩
      rw [← hx, left]
      exact hp
  exact ⟨transport (fun s => s = t),
    transport (fun s => ∃ u, (u = t ∨ M.lt u t) ∧ s = u)⟩

def outcome (M : Model S T I) (tm : T) (chosen : I) : Model S T I :=
  { M with E := fun t i => t = tm ∧ i = chosen
           R := fun t i => (tm = t ∨ M.lt tm t) ∧ i = chosen }

theorem outcome_categorical (M : Model S T I) (tm : T) (chosen : I) :
    Categorical (outcome M tm chosen) (fun _ => True) := by
  intro t i _
  constructor
  · rintro ⟨he | hl, hi⟩
    · exact Or.inl ⟨he.symm, hi⟩
    · exact Or.inr ⟨tm, hl, rfl, hi⟩
  · intro h
    rcases h with ⟨he, hi⟩ | ⟨s, hs, he, hi⟩
    · exact ⟨Or.inl he.symm, hi⟩
    · exact ⟨Or.inr (he ▸ hs), hi⟩

theorem outcome_strict (M : Model S T I) (tm t : T) (chosen : I)
    (later : M.lt tm t) (distinct : t ≠ tm) : Strict (outcome M tm chosen) :=
  ⟨t, chosen, ⟨Or.inr later, rfl⟩, fun h => distinct h.1⟩

/- III-03, Proposition 3, p. 11. For the stipulated realized token,
   strictness at a time is exactly being later than the measurement. -/
theorem outcome_strict_at_iff (M : Model S T I) (tm t : T) (chosen : I)
    (irr : ¬ M.lt tm tm) :
    (∃ i, (outcome M tm chosen).R t i ∧ ¬ (outcome M tm chosen).E t i) ↔
      M.lt tm t := by
  constructor
  · rintro ⟨i, ⟨h | h, hi⟩, hn⟩
    · exact False.elim (hn ⟨h.symm, hi⟩)
    · exact h
  · intro h
    refine ⟨chosen, ⟨Or.inr h, rfl⟩, ?_⟩
    intro he
    exact irr (he.1 ▸ h)

/- Prediction comparison is conditional on identical physical inputs. -/
structure PredictionData (Protocol State Observation Event Probability : Type) where
  evolve : Protocol → State
  observe : State → Observation
  law : State → Observation → Event → Probability

def prediction (b : PredictionData A B C E Q) (a : A) (event : E) :=
  b.law (b.evolve a) (b.observe (b.evolve a)) event

theorem prediction_eq (b c : PredictionData A B C E Q)
    (evolution : b.evolve = c.evolve) (observation : b.observe = c.observe)
    (probabilities : b.law = c.law) (a : A) (event : E) :
    prediction b a event = prediction c a event := by
  unfold prediction
  rw [evolution, observation, probabilities]

end ERL.Physics
