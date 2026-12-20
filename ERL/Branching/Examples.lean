import ERL.Branching.Semantics
import ERL.Logic.Consistency

/- A terminal counterexample to the literal last implication of IV p.8. -/
namespace ERL.Branching.Examples
open ERL.Logic

def terminalOrder : TreeOrder Unit where
  le _ _ := True
  refl _ := True.intro
  trans _ _ := True.intro
  antisymm _ _ := Subsingleton.elim _ _
  backward _ _ := Or.inl True.intro

theorem terminal_mem (h : History terminalOrder) (t : Unit) : h.mem t :=
  h.maximal (fun _ => True) (fun _ _ _ _ => Or.inl True.intro)
    (fun _ _ => True.intro) t True.intro

def terminalLive : LivePolicy terminalOrder where
  live _ _ := True
  on_history t h _ := terminal_mem h t
  nonempty t := by
    let h : History terminalOrder :=
      ⟨fun _ => True, fun _ _ _ _ => Or.inl True.intro, fun _ _ _ _ _ => True.intro⟩
    exact ⟨h, True.intro⟩
  forward _ _ _ _ _ _ := True.intro

def terminalModel : Model Consistency.emptySignature Unit Unit where
  lt _ _ := False
  E _ _ := False
  R _ _ := False
  fn f _ := nomatch f
  rel r _ _ := nomatch r

theorem terminal_categorical : Categorical terminalModel (fun _ => True) := by
  simp [Categorical, inventory, terminalModel]

theorem missing_witness :
    (¬ terminalModel.E () ()) ∧ (¬ ∃ s, terminalModel.lt s () ∧ terminalModel.E s ()) ∧
    ¬ possibleFuture terminalLive terminalModel.E (fun _ => True) () () := by
  simp [terminalModel, possibleFuture, futureOccurrence]

end ERL.Branching.Examples
