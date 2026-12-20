import ERL.Logic.Calculus

/- The two-time witness of I p.14. This establishes non-derivability for the
   represented calculus through soundness and an explicit countermodel. -/
namespace ERL.Logic.Consistency

open ERL.Logic.Calculus

def emptySignature : Sig := ⟨fun _ => Empty, fun _ => Empty⟩

def witness : Model emptySignature Bool Bool where
  lt s t := s = false ∧ t = true
  E t d := t = d
  R t d := d = false ∨ t = true
  fn f _ := nomatch f
  rel r _ _ := nomatch r

theorem witness_linear : Linear witness := by
  constructor
  · intro t
    cases t <;> simp [witness]
  constructor
  · intro a b c hab hbc
    cases a <;> cases b <;> cases c <;> simp_all [witness]
  · intro a b
    cases a <;> cases b <;> simp [witness]

theorem witness_core : Core witness := by
  constructor
  · intro t d he
    cases t <;> cases d <;> simp_all [witness]
  · intro s t d hs _
    exact Or.inr hs.2

theorem witness_categorical : Categorical witness (fun _ => True) := by
  intro t d _
  cases t <;> cases d <;> simp [witness, inventory]

theorem witness_strict : Strict witness := ⟨true, false, Or.inl rfl, by simp [witness]⟩

theorem future_reality_not_valid : ¬ (∀ s t d, witness.lt s t → witness.E t d → witness.R s d) := by
  intro h
  have hr := h false true true ⟨rfl, rfl⟩ rfl
  exact (by decide : ¬ (true = false ∨ false = true)) hr

def absurdity : Form emptySignature 0 :=
  .all (.neg (.atom (.eq (.var 0) (.var 0))))

theorem no_derivation : ¬ Deriv emptySignature absurdity := by
  intro h
  have hs := sound witness witness_linear witness_core h false Fin.elim0
  exact hs false rfl

end ERL.Logic.Consistency
