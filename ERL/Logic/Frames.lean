import ERL.Logic.Semantics

/- Distinct model restrictions from I pp.6–8 and II pp.9–10. -/
namespace ERL.Logic

def StrictPartial (M : Model S T D) :=
  (∀ t, ¬ M.lt t t) ∧ (∀ {a b c}, M.lt a b → M.lt b c → M.lt a c)

/-- II's neutral frame fixes E and R without imposing the ER core. -/
structure PartialFrame (M : Model S T D) : Prop where
  time_nonempty : Nonempty T
  domain_nonempty : Nonempty D
  order : StrictPartial M

def Linear (M : Model S T D) :=
  (∀ t, ¬ M.lt t t) ∧ (∀ {a b c}, M.lt a b → M.lt b c → M.lt a c) ∧
    (∀ a b, a = b ∨ M.lt a b ∨ M.lt b a)
def Core (M : Model S T D) :=
  (∀ t d, M.E t d → M.R t d) ∧ (∀ s t d, M.lt s t → M.E s d → M.R t d)


/-- The pure core permits R to vary independently beyond the two inclusions. -/
structure LinearCore (M : Model S T D) : Prop where
  time_nonempty : Nonempty T
  domain_nonempty : Nonempty D
  linear : Linear M
  core : Core M

def inventory (M : Model S T D) (t : T) (d : D) :=
  M.E t d ∨ ∃ s, M.lt s t ∧ M.E s d

def Categorical (M : Model S T D) (token : D → Prop) :=
  ∀ t d, token d → (M.R t d ↔ inventory M t d)

def Strict (M : Model S T D) := ∃ t d, M.R t d ∧ ¬ M.E t d

theorem linear_partial (M : Model S T D) (h : Linear M) : StrictPartial M :=
  ⟨h.1, h.2.1⟩

theorem core_iff_inventory (M : Model S T D) :
    Core M ↔ ∀ t d, inventory M t d → M.R t d := by
  constructor
  · intro h t d hd
    exact hd.elim (h.1 t d) (fun ⟨s, hs, he⟩ => h.2 s t d hs he)
  · intro h
    exact ⟨fun t d he => h t d (Or.inl he),
      fun s t d hs he => h t d (Or.inr ⟨s, hs, he⟩)⟩

theorem categorical_formula (M : Model S T D) (token : D → Prop)
    (hc : Categorical M token) (t : T) (g : Fin 1 → D)
    (ht : token (g 0)) :
    sat M t g (iffF (.atom (.real (.var 0)))
      (disj (.atom (.ex (.var 0))) (P (.atom (.ex (.var 0)))))) := by
  rw [sat_iffF, sat_disj, sat_P]
  exact hc t (g 0) ht

theorem historical_preservation (M : Model S T D) (hc : Core M)
    {s t : T} {d : D} (hst : s = t ∨ M.lt s t) (he : M.E s d) : M.R t d := by
  exact hst.elim (fun e => e ▸ hc.1 s d he) (fun h => hc.2 s t d h he)

theorem inventory_monotone (M : Model S T D)
    (trans : ∀ {a b c}, M.lt a b → M.lt b c → M.lt a c)
    {s t : T} (hst : M.lt s t) {d : D} (hd : inventory M s d) :
    inventory M t d := by
  exact Or.inr (hd.elim (fun he => ⟨s, hst, he⟩)
    (fun ⟨u, hus, he⟩ => ⟨u, trans hus hst, he⟩))

end ERL.Logic
