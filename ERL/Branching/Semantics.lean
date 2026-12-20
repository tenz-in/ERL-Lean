import ERL.Branching.Frame

/- History-relative tense and filtered agency clauses from IV pp.7–14. -/
namespace ERL.Branching
open ERL.Logic

universe u v
variable {T : Type u} {D : Type v} {o : TreeOrder T} {l : LivePolicy o}

def eval (o : TreeOrder T) (M : Model S T D) (h : History o)
    (t : T) (g : Fin n → D) : Form S n → Prop
  | .atom a => atomVal M t g a
  | .neg p => ¬ eval o M h t g p
  | .imp p q => eval o M h t g p → eval o M h t g q
  | .all p => ∀ d, eval o M h t (Fin.cases d g) p
  | .future p => ∀ u, h.mem u → o.lt t u → eval o M h u g p
  | .past p => ∀ u, h.mem u → o.lt u t → eval o M h u g p

def historicalBox (o : TreeOrder T) (t : T) (p : History o → Prop) :=
  ∀ h, h.mem t → p h
def liveBox (l : LivePolicy o) (t : T) (p : History o → Prop) :=
  ∀ h, l.live t h → p h
def stit (a : Agency o l n) (i : Fin (n+1)) (t : T) (h : History o)
    (p : History o → Prop) := ∀ k, a.choice i t h k → l.live t k → p k
def dstit (a : Agency o l n) (i : Fin (n+1)) (t : T) (h : History o)
    (p : History o → Prop) := stit a i t h p ∧ ¬ liveBox l t p

theorem liveBox_factive (l : LivePolicy o) {t : T} {h : History o}
    (hl : l.live t h) (p : History o → Prop) : liveBox l t p → p h :=
  fun hb => hb h hl

theorem stit_factive (a : Agency o l n) (i : Fin (n+1)) {t : T} {h : History o}
    (hl : l.live t h) (p : History o → Prop) : stit a i t h p → p h :=
  fun hs => hs h (a.refl i t h (l.on_history t h hl)) hl

/- IV-05, Proposition 5, p. 13: deliberative STIT entails its operand
   at a live evaluation history. -/
theorem dstit_factive (a : Agency o l n) (i : Fin (n+1)) {t : T} {h : History o}
    (hl : l.live t h) (p : History o → Prop) : dstit a i t h p → p h :=
  fun hs => stit_factive a i hl p hs.1

def futureOccurrence (o : TreeOrder T) (E : T → D → Prop) (t : T)
    (h : History o) (d : D) := ∃ u, h.mem u ∧ o.lt t u ∧ E u d
def possibleFuture (l : LivePolicy o) (E : T → D → Prop) (token : D → Prop)
    (t : T) (d : D) :=
  token d ∧ ¬ E t d ∧ ¬ (∃ s, o.lt s t ∧ E s d) ∧
    ∃ h, l.live t h ∧ futureOccurrence o E t h d

/- IV-01, Lemma 1, p. 3. The past witness can be restricted to any
   history through the evaluation moment for moment-indexed occurrence. -/
theorem token_reality_history_iff (o : TreeOrder T) (h : History o)
    (M : Model S T D) (token : D → Prop) (hc : Categorical M token)
    {t : T} {d : D} (ht : h.mem t) (hd : token d)
    (agree : ∀ s, M.lt s t ↔ o.lt s t) :
    M.R t d ↔ M.E t d ∨ ∃ s, h.mem s ∧ o.lt s t ∧ M.E s d := by
  have past : (∃ s, M.lt s t ∧ M.E s d) ↔
      ∃ s, h.mem s ∧ o.lt s t ∧ M.E s d := by
    constructor
    · rintro ⟨s, hs, he⟩
      exact (shared_past o h ht M.E d).1 ⟨s, (agree s).1 hs, he⟩
    · intro hp
      obtain ⟨s, hs, he⟩ := (shared_past o h ht M.E d).2 hp
      exact ⟨s, (agree s).2 hs, he⟩
  exact (hc t d hd).trans (or_congr Iff.rfl past)

/-- IV p.8, with the Product Owner's retained live-witness premise. -/
theorem corrected_status (l : LivePolicy o) (M : Model S T D) (token : D → Prop)
    (hc : Categorical M token) {t : T} {d : D} (ht : token d) (he : ¬ M.E t d)
    (hp : ¬ ∃ s, o.lt s t ∧ M.E s d)
    (agree : ∀ s, M.lt s t ↔ o.lt s t)
    (hf : ∃ h, l.live t h ∧ futureOccurrence o M.E t h d) :
    possibleFuture l M.E token t d ∧ ¬ M.R t d := by
  refine ⟨⟨ht, he, hp, hf⟩, ?_⟩
  intro hr
  rcases (hc t d ht).1 hr with h | ⟨s, hs, h⟩
  · exact he h
  · exact hp ⟨s, (agree s).1 hs, h⟩

def historyPastStatus (o : TreeOrder T) (E : T → D → Prop) (token : D → Prop)
    (t : T) (h : History o) (d : D) :=
  token d ∧ (∃ s, h.mem s ∧ o.lt s t ∧ E s d) ∧ ¬ E t d

/- IV-02, p. 8. The three statuses are disjoint, and Past agrees on
   histories through t. PossibleFuture retains its live witness. -/
theorem status_separation_history (l : LivePolicy o) (E : T → D → Prop)
    (token : D → Prop) {t : T} {d : D} (h k : History o)
    (hh : h.mem t) (hk : k.mem t) :
    ¬ ((token d ∧ E t d) ∧ historyPastStatus o E token t h d) ∧
    ¬ ((token d ∧ E t d) ∧ possibleFuture l E token t d) ∧
    ¬ (historyPastStatus o E token t h d ∧ possibleFuture l E token t d) ∧
    (historyPastStatus o E token t h d ↔ historyPastStatus o E token t k d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun ⟨he, hp⟩ => hp.2.2 he.2
  · exact fun ⟨he, hf⟩ => hf.2.1 he.2
  · rintro ⟨hp, hf⟩
    obtain ⟨s, _, hs, he⟩ := hp.2.1
    exact hf.2.2.1 ⟨s, hs, he⟩
  · unfold historyPastStatus
    exact and_congr Iff.rfl (and_congr
      ((shared_past o h hh E d).symm.trans (shared_past o k hk E d)) Iff.rfl)

/- IV-03, Theorem 3, p. 10. The tier preservation condition lifts to
   the history-relative occurrence-or-past formula. -/
theorem historical_preservation_eval (o : TreeOrder T) (M : Model S T D)
    (core : Core M) (agree : ∀ s t, o.lt s t → M.lt s t)
    (h : History o) (t : T) (g : Fin n → D) (i : Fin n) :
    eval o M h t g
      (.imp (disj (.atom (.ex (.var i))) (P (.atom (.ex (.var i)))))
        (.atom (.real (.var i)))) := by
  classical
  change ((¬ M.E t (g i) → ¬ (∀ u, h.mem u → o.lt u t → ¬ M.E u (g i))) →
    M.R t (g i))
  intro hd
  by_cases he : M.E t (g i)
  · exact core.1 t (g i) he
  · have hp := hd he
    apply Classical.byContradiction
    intro hr
    apply hp
    intro u _ hut heu
    exact hr (core.2 u t (g i) (agree u t hut) heu)

/- IV-04 uses the defined tense diamonds and the universal future. -/
def noReturn (tok : S.rel 1) : Form S 0 :=
  let e : Form S 1 := .atom (.ex (.var 0))
  let marker : Form S 1 := .atom (.rel tok (fun _ => .var 0))
  .all (.imp (conj marker (conj (P e) (.neg e))) (.future (.neg e)))

/- The live policy supplies a history through each moment for the converse. -/
theorem nonrecurrence_eval_iff (o : TreeOrder T) (l : LivePolicy o)
    (M : Model S T D) (tok : S.rel 1) (token : D → Prop)
    (htok : ∀ t d, M.rel tok t (fun _ => d) ↔ token d) :
    TokenNonrecurrence o M.E token ↔
      ∀ t h, h.mem t → ∀ g : Fin 0 → D, eval o M h t g (noReturn tok) := by
  classical
  have truth (t : T) (h : History o) (g : Fin 0 → D) :
      eval o M h t g (noReturn tok) ↔
        ∀ d, token d → (∃ s, h.mem s ∧ o.lt s t ∧ M.E s d) →
          ¬ M.E t d → ∀ v, h.mem v → o.lt t v → ¬ M.E v d := by
    simp [noReturn, eval, conj, P, atomVal, val, htok, Classical.not_forall, and_assoc]
  constructor
  · intro hn t h _ g
    apply (truth t h g).2
    rintro d hd ⟨s, _, hst, hs⟩ ht v _ htv
    exact hn d hd s t v hst.1 htv.1 hs ht
  · intro hv d hd s t v hst htv hs ht hvE
    have hst' : o.lt s t := ⟨hst, fun e => ht (e ▸ hs)⟩
    have htv' : o.lt t v := ⟨htv, fun e => ht (e ▸ hvE)⟩
    obtain ⟨h, hl⟩ := l.nonempty v
    have hvh := l.on_history v h hl
    have hth := past_mem o h hvh htv
    have hsh := past_mem o h hvh (o.trans hst htv)
    exact (truth t h (fun i => Fin.elim0 i)).1 (hv t h hth _) d hd
      ⟨s, hsh, hst', hs⟩ ht v hvh htv' hvE

/-- A supplied completed history must belong to the original effective cell. -/
theorem guaranteed_reality (a : Agency o l n) (ont : Ontology o M token)
    (i : Fin (n+1)) {t : T} {h actual : History o} {d : D}
    (guarantee : stit a i t h (fun k => futureOccurrence o M.E t k d))
    (chosen : a.choice i t h actual) (live : l.live t actual)
    : ∃ u, actual.mem u ∧ o.lt t u ∧ M.E u d ∧ ∀ v, o.le u v → M.R v d := by
  obtain ⟨u, hu, htu, he⟩ := guarantee actual chosen live
  classical
  refine ⟨u, hu, htu, he, ?_⟩
  intro v huv
  apply historical_preservation M ont.core (he := he)
  by_cases heq : u = v
  · exact Or.inl heq
  · exact Or.inr ((ont.order_agrees u v).2 ⟨huv, heq⟩)

/- IV-06, Proposition 6, p. 14: transfer from the tense formula at
   the effective cell to the supplied completed live continuation. -/
theorem stit_future_eval_transfer (a : Agency o l n) (ont : Ontology o M token)
    (i : Fin (n+1)) {t : T} {h actual : History o} (g : Fin 1 → D)
    (guarantee : stit a i t h (fun k =>
      eval o M k t g (F (.atom (.ex (.var 0))))))
    (chosen : a.choice i t h actual) (live : l.live t actual) :
    ∃ u, actual.mem u ∧ o.lt t u ∧ M.E u (g 0) ∧
      ∀ v, actual.mem v → o.le u v → M.R v (g 0) := by
  classical
  have future (k : History o) :
      eval o M k t g (F (.atom (.ex (.var 0)))) ↔ futureOccurrence o M.E t k (g 0) := by
    simp [F, eval, atomVal, val, futureOccurrence, Classical.not_forall]
  have hs : stit a i t h (fun k => futureOccurrence o M.E t k (g 0)) :=
    fun k hc hl => (future k).1 (guarantee k hc hl)
  obtain ⟨u, hu, htu, he, hr⟩ := guaranteed_reality a ont i hs chosen live
  exact ⟨u, hu, htu, he, fun v _ huv => hr v huv⟩

end ERL.Branching
