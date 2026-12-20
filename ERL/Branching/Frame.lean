import ERL.Logic.Frames

/- Order and history interfaces from IV pp.3–5. These are explicit model
   hypotheses, separate from the linear and partial-order classes of I–II. -/
namespace ERL.Branching

universe u

structure TreeOrder (T : Type u) where
  le : T → T → Prop
  refl : ∀ t, le t t
  trans : ∀ {a b c}, le a b → le b c → le a c
  antisymm : ∀ {a b}, le a b → le b a → a = b
  backward : ∀ {a b t}, le a t → le b t → le a b ∨ le b a

def TreeOrder.lt (o : TreeOrder T) (a b : T) := o.le a b ∧ a ≠ b
def TreeOrder.cover (o : TreeOrder T) (a b : T) :=
  o.lt a b ∧ ∀ c, o.lt a c → o.lt c b → False

theorem TreeOrder.lt_irrefl (o : TreeOrder T) (t : T) : ¬ o.lt t t :=
  fun h => h.2 rfl

theorem TreeOrder.lt_trans (o : TreeOrder T) {a b c : T}
    (hab : o.lt a b) (hbc : o.lt b c) : o.lt a c := by
  refine ⟨o.trans hab.1 hbc.1, ?_⟩
  intro hac
  subst c
  exact hab.2 (o.antisymm hab.1 hbc.1)

def Chain (o : TreeOrder T) (h : T → Prop) :=
  ∀ a b, h a → h b → o.le a b ∨ o.le b a

/-- A history is a maximal chain, with maximality over all predicates on T. -/
structure History (o : TreeOrder T) where
  mem : T → Prop
  chain : Chain o mem
  maximal : ∀ k : T → Prop, Chain o k → (∀ t, mem t → k t) → ∀ t, k t → mem t

theorem past_mem (o : TreeOrder T) (h : History o) {u t : T}
    (ht : h.mem t) (hut : o.le u t) : h.mem u := by
  have comp : ∀ v, h.mem v → o.le u v ∨ o.le v u := by
    intro v hv
    rcases h.chain t v ht hv with htv | hvt
    · exact Or.inl (o.trans hut htv)
    · exact o.backward hut hvt
  let k := fun x => h.mem x ∨ x = u
  have hk : Chain o k := by
    intro a b ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact h.chain a b ha hb
    · subst b; exact (comp a ha).symm
    · subst a; exact comp b hb
    · subst a; subst b; exact Or.inl (o.refl u)
  exact h.maximal k hk (fun _ hx => Or.inl hx) u (Or.inr rfl)

theorem shared_past (o : TreeOrder T) (h : History o) {t : T}
    (ht : h.mem t) (E : T → D → Prop) (d : D) :
    (∃ s, o.lt s t ∧ E s d) ↔ (∃ s, h.mem s ∧ o.lt s t ∧ E s d) := by
  constructor
  · rintro ⟨s, hs, he⟩
    exact ⟨s, past_mem o h ht hs.1, hs, he⟩
  · rintro ⟨s, _, hs, he⟩
    exact ⟨s, hs, he⟩

/-- A live filter and its forward persistence. Later entry remains possible. -/
structure LivePolicy (o : TreeOrder T) where
  live : T → History o → Prop
  on_history : ∀ t h, live t h → h.mem t
  nonempty : ∀ t, ∃ h, live t h
  forward : ∀ t u h, live t h → o.le t u → h.mem u → live u h

/-- Lawfulness is supplied for immediate edges. It does not select a future. -/
structure Transitions (o : TreeOrder T) (p : LivePolicy o) where
  lawful : T → T → Prop
  cover : ∀ t u, lawful t u → o.cover t u
  live_lawful : ∀ t h u v, p.live t h → o.le t u → h.mem u → h.mem v →
    o.cover u v → lawful u v

def TokenNonrecurrence (o : TreeOrder T) (E : T → D → Prop) (token : D → Prop) :=
  ∀ d, token d → ∀ u t v, o.le u t → o.le t v → E u d → ¬ E t d → ¬ E v d

theorem nonrecurrence_iff_convex (o : TreeOrder T) (E : T → D → Prop) (token : D → Prop) :
    TokenNonrecurrence o E token ↔
      ∀ d, token d → ∀ u t v, o.le u t → o.le t v → E u d → E v d → E t d := by
  classical
  constructor
  · intro h d hd u t v hut htv hu hv
    by_cases ht : E t d
    · exact ht
    · exact False.elim (h d hd u t v hut htv hu ht hv)
  · intro h d hd u t v hut htv hu ht hv
    exact ht (h d hd u t v hut htv hu hv)

/-- The ontology is separate from the choice and transition data. -/
structure Ontology (o : TreeOrder T) (M : ERL.Logic.Model S T D) (token : D → Prop) : Prop where
  time_nonempty : Nonempty T
  domain_nonempty : Nonempty D
  order_agrees : ∀ s t, M.lt s t ↔ o.lt s t
  core : ERL.Logic.Core M
  categorical : ERL.Logic.Categorical M token
  nonrecurrence : TokenNonrecurrence o M.E token

/-- Finite nonempty agents are indexed by Fin (n+1). Choice is defined on all
    histories through the moment, including non-live histories. -/
structure Agency (o : TreeOrder T) (p : LivePolicy o) (n : Nat) where
  choice : Fin (n+1) → T → History o → History o → Prop
  on_history : ∀ i t h k, choice i t h k → h.mem t ∧ k.mem t
  refl : ∀ i t h, h.mem t → choice i t h h
  symm : ∀ i t h k, choice i t h k → choice i t k h
  trans : ∀ i t h k l, choice i t h k → choice i t k l → choice i t h l
  independent : ∀ t (f : Fin (n+1) → History o), (∀ i, (f i).mem t) →
    ∃ h, p.live t h ∧ ∀ i, choice i t (f i) h
  ncuh : ∀ i t h k u, h.mem t → k.mem t → o.lt t u → h.mem u → k.mem u →
    choice i t h k

end ERL.Branching
