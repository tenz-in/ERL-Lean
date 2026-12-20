import ERL.Logic.RealityReduct

/- Phase 0 II-09, ERL II Corollary 9, p. 17. Reflection on the
   defining sentence suffices for the obstruction. -/
namespace ERL.Logic.TranslationObstruction
open ERL.Logic.RealityReduct
open ERL.Logic.Elimination (noR)

def definitionSentence (δ : Form S 1) : Form S 0 :=
  .all (iffF (.atom (.real (.var 0))) δ)

def translatedSentence (δ : Form S 1) : Form S 0 := .all (iffF δ δ)

def ValidOn (K : Model S Unit (Fin 3) → Prop) (p : Form S 0) :=
  ∀ M, K M → ∀ t g, sat M t g p

theorem translated_valid (M : Model S T D) (δ : Form S 1) :
    ∀ t g, sat M t g (translatedSentence δ) := by
  intro t g d
  change sat M t (Fin.cases d g) (iffF δ δ)
  rw [sat_iffF]

theorem definition_valid_iff (M : Model S T D) (δ : Form S 1) :
    (∀ t g, sat M t g (definitionSentence δ)) ↔ DefinesR M δ := by
  constructor
  · intro h t g
    have hh := h t Fin.elim0 (g 0)
    change sat M t (Fin.cases (g 0) Fin.elim0) (iffF (.atom (.real (.var 0))) δ) at hh
    rw [sat_iffF] at hh
    have he : Fin.cases (g 0) Fin.elim0 = g := by
      funext i
      exact Fin.cases rfl (fun j => Fin.elim0 j) i
    rw [he] at hh
    exact hh.symm
  · intro h t g d
    change sat M t (Fin.cases d g) (iffF (.atom (.real (.var 0))) δ)
    rw [sat_iffF]
    exact (h t (Fin.cases d g)).symm

/- A uniform compositional replacement sends the test sentence to the
   displayed tautology. Reflection alone on that sentence is impossible.
   The hypothesis also permits translations specified up to validity. -/
theorem no_reflecting_translation (S : Sig) (K : Model S Unit (Fin 3) → Prop)
    (h₁ : K (withR (base S) rOne)) (h₂ : K (withR (base S) rTwo))
    (δ : Form S 1) (hδ : noR δ) (τ : Form S 0 → Form S 0)
    (htest : ValidOn K (τ (definitionSentence δ)) ↔ ValidOn K (translatedSentence δ)) :
    ¬ (ValidOn K (τ (definitionSentence δ)) → ValidOn K (definitionSentence δ)) := by
  intro reflect
  have ht : ValidOn K (translatedSentence δ) := fun M _ => translated_valid M δ
  have hd := reflect (htest.2 ht)
  apply no_uniform_definition S K h₁ h₂
  exact ⟨δ, hδ, fun M hm => (definition_valid_iff M δ).1 (hd M hm)⟩

end ERL.Logic.TranslationObstruction
