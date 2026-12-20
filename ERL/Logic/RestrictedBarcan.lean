import ERL.Logic.Frames

/- Phase 0 experiment I-04, ERL I Proposition 4, pp. 15–16.
   Two-time, two-individual countermodels for E-restricted quantification. -/
namespace ERL.Logic.RestrictedBarcan

def signature : Sig where
  fn := fun _ => Empty
  rel := fun _ => Unit

/- Reversing time also reverses the historical closure. The unary predicate
   holds only at time true, of the individual selected by q. -/
def model (reverse q : Bool) : Model signature Bool Bool where
  lt := fun s t => if reverse then s = true ∧ t = false else s = false ∧ t = true
  E := fun t d => d = t
  R := fun t d => if reverse then d = true ∨ t = false else d = false ∨ t = true
  fn := fun f _ => nomatch f
  rel := fun {k} _ t ds => match k with
    | 0 => False
    | _ + 1 => t = true ∧ ds 0 = q

def qAtom : Form signature 1 :=
  .atom (.rel (k := 1) () (fun _ => .var 0))

theorem linear_core (reverse q : Bool) : LinearCore (model reverse q) := by
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · cases reverse <;> constructor
    · intro t; cases t <;> simp [model]
    · constructor
      · intro a b c hab hbc
        simp [model] at hab hbc
        exact False.elim (Bool.noConfusion (hab.2.symm.trans hbc.1))
      · intro a b; cases a <;> cases b <;> simp [model]
    · intro t; cases t <;> simp [model]
    · constructor
      · intro a b c hab hbc
        simp [model] at hab hbc
        exact False.elim (Bool.noConfusion (hab.2.symm.trans hbc.1))
      · intro a b; cases a <;> cases b <;> simp [model]
  · constructor
    · intro t d he
      cases reverse <;> cases t <;> cases d <;> simp_all [model]
    · intro s t d h he
      cases reverse <;> simp [model] at h ⊢
      · exact Or.inr h.2
      · exact Or.inr h.2

theorem categorical (reverse q : Bool) : ∀ t d,
    (model reverse q).R t d ↔ inventory (model reverse q) t d := by
  intro t d
  cases reverse <;> cases t <;> cases d <;> simp [inventory, model]

theorem forward_failure :
    sat (model false false) false Fin.elim0 (allE (.future qAtom)) ∧
      ¬ sat (model false false) false Fin.elim0 (.future (allE qAtom)) := by
  constructor
  · intro d hd s hs
    cases d <;> cases s <;> simp_all [sat, atomVal, val, model, qAtom]
  · intro h
    have hh := h true ⟨rfl, rfl⟩ true rfl
    simp [sat, atomVal, val, model, qAtom] at hh

theorem converse_failure :
    sat (model false true) false Fin.elim0 (.future (allE qAtom)) ∧
      ¬ sat (model false true) false Fin.elim0 (allE (.future qAtom)) := by
  constructor
  · intro s hs d hd
    cases s <;> cases d <;> simp_all [sat, atomVal, val, model, qAtom]
  · intro h
    have hh := h false rfl true ⟨rfl, rfl⟩
    simp [sat, atomVal, val, model, qAtom] at hh

theorem past_forward_failure :
    sat (model true false) false Fin.elim0 (allE (.past qAtom)) ∧
      ¬ sat (model true false) false Fin.elim0 (.past (allE qAtom)) := by
  constructor
  · intro d hd s hs
    cases d <;> cases s <;> simp_all [sat, atomVal, val, model, qAtom]
  · intro h
    have hh := h true ⟨rfl, rfl⟩ true rfl
    simp [sat, atomVal, val, model, qAtom] at hh

theorem past_converse_failure :
    sat (model true true) false Fin.elim0 (.past (allE qAtom)) ∧
      ¬ sat (model true true) false Fin.elim0 (allE (.past qAtom)) := by
  constructor
  · intro s hs d hd
    cases s <;> cases d <;> simp_all [sat, atomVal, val, model, qAtom]
  · intro h
    have hh := h false rfl true ⟨rfl, rfl⟩
    simp [sat, atomVal, val, model, qAtom] at hh

end ERL.Logic.RestrictedBarcan
