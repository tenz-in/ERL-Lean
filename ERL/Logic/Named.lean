import ERL.Logic.Semantics

/- Named fragment of I pp.4–5. Contexts list nearest binders first. -/
namespace ERL.Logic.Named
open ERL.Logic

inductive Formula where
  | existsNow : String → Formula
  | all : String → Formula → Formula
  | conj : Formula → Formula → Formula
  | neg : Formula → Formula
  | imp : Formula → Formula → Formula
  | future : Formula → Formula
  | past : Formula → Formula

def resolve (x : String) : (names : List String) → Option (Fin names.length)
  | [] => none
  | y :: ys => if x = y then some ⟨0, Nat.zero_lt_succ _⟩ else (resolve x ys).map Fin.succ

def translate (S : Sig) (names : List String) : Formula → Option (Form S names.length)
  | .existsNow x => (resolve x names).map (fun i => .atom (.ex (.var i)))
  | .all x p => (translate S (x :: names) p).map Form.all
  | .conj p q => do
      let a ← translate S names p
      let b ← translate S names q
      pure (ERL.Logic.conj a b)
  | .neg p => (translate S names p).map Form.neg
  | .imp p q => do
      let a ← translate S names p
      let b ← translate S names q
      pure (Form.imp a b)
  | .future p => (translate S names p).map Form.future
  | .past p => (translate S names p).map Form.past

def closed (S : Sig) (p : Formula) : Option (Form S 0) := translate S [] p

/- Free occurrence and the direct, unrenamed free-for test for a variable. -/
def occursFree (x : String) : Formula → Bool
  | .existsNow z => x == z
  | .all z p => x != z && occursFree x p
  | .conj p q => occursFree x p || occursFree x q
  | .neg p => occursFree x p
  | .imp p q => occursFree x p || occursFree x q
  | .future p | .past p => occursFree x p

inductive FreeOccurrence (x : String) : Formula → Prop where
  | atom : FreeOccurrence x (.existsNow x)
  | under {z p} : x ≠ z → FreeOccurrence x p → FreeOccurrence x (.all z p)
  | left {p q} : FreeOccurrence x p → FreeOccurrence x (.conj p q)
  | right {p q} : FreeOccurrence x q → FreeOccurrence x (.conj p q)
  | neg {p} : FreeOccurrence x p → FreeOccurrence x (.neg p)
  | impLeft {p q} : FreeOccurrence x p → FreeOccurrence x (.imp p q)
  | impRight {p q} : FreeOccurrence x q → FreeOccurrence x (.imp p q)
  | future {p} : FreeOccurrence x p → FreeOccurrence x (.future p)
  | past {p} : FreeOccurrence x p → FreeOccurrence x (.past p)

theorem occursFree_correct (x : String) (p : Formula) :
    occursFree x p = true ↔ FreeOccurrence x p := by
  induction p with
  | existsNow z =>
    simp only [occursFree, beq_iff_eq]
    constructor
    · intro h; subst z; exact .atom
    · intro h; cases h; rfl
  | all z p ih =>
    simp only [occursFree, Bool.and_eq_true, bne_iff_ne, ih]
    constructor
    · rintro ⟨h, hp⟩; exact .under h hp
    · intro h; cases h with | under h hp => exact ⟨h, hp⟩
  | conj p q ip iq =>
    simp only [occursFree, Bool.or_eq_true, ip, iq]
    constructor
    · rintro (h | h); exact .left h; exact .right h
    · intro h; cases h with | left h => exact Or.inl h | right h => exact Or.inr h
  | neg p ih =>
    simp only [occursFree, ih]
    constructor
    · exact FreeOccurrence.neg
    · intro h; cases h with | neg h => exact h
  | imp p q ip iq =>
    simp only [occursFree, Bool.or_eq_true, ip, iq]
    constructor
    · rintro (h | h); exact .impLeft h; exact .impRight h
    · intro h; cases h with | impLeft h => exact Or.inl h | impRight h => exact Or.inr h
  | future p ih =>
    simp only [occursFree, ih]
    constructor
    · exact FreeOccurrence.future
    · intro h; cases h with | future h => exact h
  | past p ih =>
    simp only [occursFree, ih]
    constructor
    · exact FreeOccurrence.past
    · intro h; cases h with | past h => exact h

def freeForCheck (replacement target : String) : Formula → Bool
  | .existsNow _ => true
  | .all binder p =>
    if binder = target then true
    else if binder = replacement then !(occursFree target p)
    else freeForCheck replacement target p
  | .conj p q => freeForCheck replacement target p && freeForCheck replacement target q
  | .neg p => freeForCheck replacement target p
  | .imp p q => freeForCheck replacement target p && freeForCheck replacement target q
  | .future p | .past p => freeForCheck replacement target p

inductive FreeFor (replacement target : String) : Formula → Prop where
  | atom (z) : FreeFor replacement target (.existsNow z)
  | shadow (p) : FreeFor replacement target (.all target p)
  | captureBinder {p} : replacement ≠ target → ¬ FreeOccurrence target p →
      FreeFor replacement target (.all replacement p)
  | other {binder p} : binder ≠ target → binder ≠ replacement →
      FreeFor replacement target p → FreeFor replacement target (.all binder p)
  | conj {p q} : FreeFor replacement target p → FreeFor replacement target q →
      FreeFor replacement target (.conj p q)
  | neg {p} : FreeFor replacement target p → FreeFor replacement target (.neg p)
  | imp {p q} : FreeFor replacement target p → FreeFor replacement target q →
      FreeFor replacement target (.imp p q)
  | future {p} : FreeFor replacement target p → FreeFor replacement target (.future p)
  | past {p} : FreeFor replacement target p → FreeFor replacement target (.past p)

theorem freeForCheck_correct (replacement target : String) (p : Formula) :
    freeForCheck replacement target p = true ↔ FreeFor replacement target p := by
  induction p with
  | existsNow z => simp [freeForCheck, FreeFor.atom]
  | all binder p ih =>
    by_cases ht : binder = target
    · subst binder; simp [freeForCheck, FreeFor.shadow]
    · by_cases hr : binder = replacement
      · subst binder
        simp only [freeForCheck, ht, if_false, if_true, Bool.not_eq_true']
        constructor
        · intro h; apply FreeFor.captureBinder ht
          intro hf; have := (occursFree_correct target p).2 hf; simp [h] at this
        · intro h; cases h with
          | shadow _ => contradiction
          | captureBinder _ hf =>
            cases hv : occursFree target p <;> simp_all [occursFree_correct]
          | other _ h _ => exact False.elim (h rfl)
      · simp only [freeForCheck, ht, hr, if_false, ih]
        constructor
        · exact FreeFor.other ht hr
        · intro h; cases h with
          | shadow _ => contradiction
          | captureBinder _ _ => contradiction
          | other _ _ hp => exact hp
  | conj p q ip iq =>
    simp only [freeForCheck, Bool.and_eq_true, ip, iq]
    constructor
    · rintro ⟨hp, hq⟩; exact .conj hp hq
    · intro h; cases h with | conj hp hq => exact ⟨hp, hq⟩
  | neg p ih =>
    simp only [freeForCheck, ih]
    constructor
    · exact FreeFor.neg
    · intro h; cases h with | neg h => exact h
  | imp p q ip iq =>
    simp only [freeForCheck, Bool.and_eq_true, ip, iq]
    constructor
    · rintro ⟨hp, hq⟩; exact .imp hp hq
    · intro h; cases h with | imp hp hq => exact ⟨hp, hq⟩
  | future p ih =>
    simp only [freeForCheck, ih]
    constructor
    · exact FreeFor.future
    · intro h; cases h with | future h => exact h
  | past p ih =>
    simp only [freeForCheck, ih]
    constructor
    · exact FreeFor.past
    · intro h; cases h with | past h => exact h

example : freeForCheck "y" "x" (.all "y" (.existsNow "x")) = false := rfl
example : freeForCheck "y" "x" (.all "z" (.existsNow "x")) = true := rfl
example : freeForCheck "y" "x" (.all "x" (.all "y" (.existsNow "x"))) = true := rfl

def update (ρ : String → D) (x : String) (d : D) : String → D :=
  fun y => if y = x then d else ρ y

def evaluate (M : Model S T D) (t : T) (ρ : String → D) : Formula → Prop
  | .existsNow x => M.E t (ρ x)
  | .all x p => ∀ d, evaluate M t (update ρ x d) p
  | .conj p q => evaluate M t ρ p ∧ evaluate M t ρ q
  | .neg p => ¬ evaluate M t ρ p
  | .imp p q => evaluate M t ρ p → evaluate M t ρ q
  | .future p => ∀ u, M.lt t u → evaluate M u ρ p
  | .past p => ∀ u, M.lt u t → evaluate M u ρ p

def substitute (replacement target : String) : Formula → Formula
  | .existsNow z => .existsNow (if z = target then replacement else z)
  | .all z p => .all z (if z = target then p else substitute replacement target p)
  | .conj p q => .conj (substitute replacement target p) (substitute replacement target q)
  | .neg p => .neg (substitute replacement target p)
  | .imp p q => .imp (substitute replacement target p) (substitute replacement target q)
  | .future p => .future (substitute replacement target p)
  | .past p => .past (substitute replacement target p)

theorem evaluate_congr (p : Formula) (M : Model S T D) (t : T) :
    ∀ ρ σ, (∀ x, FreeOccurrence x p → ρ x = σ x) →
      (evaluate M t ρ p ↔ evaluate M t σ p) := by
  induction p generalizing t with
  | existsNow z =>
    intro ρ σ h
    change M.E t (ρ z) ↔ M.E t (σ z)
    rw [h z FreeOccurrence.atom]
  | all z p ih =>
    intro ρ σ h
    change (∀ d, evaluate M t (update ρ z d) p) ↔ ∀ d, evaluate M t (update σ z d) p
    apply forall_congr'
    intro d
    apply ih
    intro x hx
    by_cases hname : x = z
    · simp [update, hname]
    · simp [update, hname, h x (FreeOccurrence.under hname hx)]
  | conj p q ip iq =>
    intro ρ σ h
    exact and_congr (ip t ρ σ (fun x hx => h x (.left hx)))
      (iq t ρ σ (fun x hx => h x (.right hx)))
  | neg p ih =>
    intro ρ σ h
    exact not_congr (ih t ρ σ (fun x hx => h x (.neg hx)))
  | imp p q ip iq =>
    intro ρ σ h
    exact imp_congr (ip t ρ σ (fun x hx => h x (.impLeft hx)))
      (iq t ρ σ (fun x hx => h x (.impRight hx)))
  | future p ih =>
    intro ρ σ h
    exact forall_congr' (fun u => imp_congr_right (fun _ => ih u ρ σ (fun x hx => h x (.future hx))))
  | past p ih =>
    intro ρ σ h
    exact forall_congr' (fun u => imp_congr_right (fun _ => ih u ρ σ (fun x hx => h x (.past hx))))

theorem substitute_absent (replacement target : String) (p : Formula)
    (h : ¬ FreeOccurrence target p) : substitute replacement target p = p := by
  induction p with
  | existsNow z =>
    have hz : z ≠ target := by
      intro he; subst z; exact h FreeOccurrence.atom
    simp [substitute, hz]
  | all z p ih =>
    by_cases hz : z = target
    · simp [substitute, hz]
    · have hp : ¬ FreeOccurrence target p := fun hp => h (FreeOccurrence.under (Ne.symm hz) hp)
      simp [substitute, hz, ih hp]
  | conj p q ip iq =>
    simp [substitute, ip (fun hp => h (.left hp)), iq (fun hq => h (.right hq))]
  | neg p ih => simp [substitute, ih (fun hp => h (.neg hp))]
  | imp p q ip iq =>
    simp [substitute, ip (fun hp => h (.impLeft hp)), iq (fun hq => h (.impRight hq))]
  | future p ih => simp [substitute, ih (fun hp => h (.future hp))]
  | past p ih => simp [substitute, ih (fun hp => h (.past hp))]

theorem substitution_semantics (replacement target : String) (p : Formula)
    (hf : FreeFor replacement target p) (M : Model S T D) (t : T) (ρ : String → D) :
    evaluate M t ρ (substitute replacement target p) ↔
      evaluate M t (update ρ target (ρ replacement)) p := by
  induction hf generalizing ρ t with
  | atom z =>
    by_cases hz : z = target <;> simp [substitute, evaluate, update, hz]
  | shadow p =>
    simp only [substitute, if_pos rfl, evaluate]
    apply forall_congr'
    intro d
    apply evaluate_congr
    intro x hx
    by_cases hxt : x = target <;> simp [update, hxt]
  | @captureBinder p hne hn =>
    simp only [substitute, if_neg hne, evaluate]
    rw [substitute_absent replacement target p hn]
    apply forall_congr'
    intro d
    apply evaluate_congr
    intro x hx
    have hxt : x ≠ target := fun he => hn (he ▸ hx)
    simp [update, hxt]
  | @other binder p ht hr hf ih =>
    simp only [substitute, if_neg ht, evaluate]
    apply forall_congr'
    intro d
    have h := ih t (update ρ binder d)
    have he : update (update ρ binder d) target ((update ρ binder d) replacement) =
        update (update ρ target (ρ replacement)) binder d := by
      funext x
      simp only [update]
      have hr' : replacement ≠ binder := Ne.symm hr
      by_cases hxb : x = binder <;> by_cases hxt : x = target <;> simp_all
    rw [he] at h
    exact h
  | conj hp hq ip iq =>
    exact and_congr (ip t ρ) (iq t ρ)
  | neg hp ih => exact not_congr (ih t ρ)
  | imp hp hq ip iq => exact imp_congr (ip t ρ) (iq t ρ)
  | future hp ih => exact forall_congr' (fun u => imp_congr_right (fun _ => ih u ρ))
  | past hp ih => exact forall_congr' (fun u => imp_congr_right (fun _ => ih u ρ))

example : substitute "y" "x" (.all "x" (.existsNow "x")) =
    .all "x" (.existsNow "x") := rfl
example : substitute "y" "x" (.all "z" (.existsNow "x")) =
    .all "z" (.existsNow "y") := rfl

def Corresponds (names : List String) (ρ : String → D) (g : Fin names.length → D) :=
  ∀ x i, resolve x names = some i → ρ x = g i

theorem corresponds_extend (names : List String) (ρ : String → D)
    (g : Fin names.length → D) (h : Corresponds names ρ g) (x : String) (d : D) :
    Corresponds (x :: names) (update ρ x d) (Fin.cases d g) := by
  intro y i hi
  by_cases hy : y = x
  · subst y
    simp [resolve] at hi
    subst i
    simp [update]
  · simp [resolve, hy] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    simpa [update, hy] using h y j hj

theorem correspondence (p : Formula) : ∀ (names : List String) (M : Model S T D)
    (t : T) (ρ : String → D) (g : Fin names.length → D) (q : Form S names.length),
    Corresponds names ρ g → translate S names p = some q →
    (evaluate M t ρ p ↔ sat M t g q) := by
  induction p with
  | existsNow x =>
    intro names M t ρ g q hc ht
    cases hi : resolve x names with
    | none => simp [translate, hi] at ht
    | some i =>
      simp [translate, hi] at ht
      subst q
      change M.E t (ρ x) ↔ M.E t (g i)
      rw [hc x i hi]
  | all x p ih =>
    intro names M t ρ g q hc ht
    cases hr : translate S (x :: names) p with
    | none => simp [translate, hr] at ht
    | some r =>
      simp [translate, hr] at ht
      subst q
      change (∀ d, evaluate M t (update ρ x d) p) ↔
        (∀ d, sat M t (Fin.cases d g) r)
      exact forall_congr' (fun d => ih (x :: names) M t (update ρ x d)
        (Fin.cases d g) r (corresponds_extend names ρ g hc x d) hr)
  | conj p q ip iq =>
    intro names M t ρ g result hc ht
    cases hp : translate S names p with
    | none => simp [translate, hp] at ht
    | some a =>
      cases hq : translate S names q with
      | none => simp [translate, hp, hq] at ht
      | some b =>
        simp [translate, hp, hq] at ht
        subst result
        rw [sat_conj]
        exact and_congr (ip names M t ρ g a hc hp) (iq names M t ρ g b hc hq)
  | neg p ih =>
    intro names M t ρ g result hc ht
    cases hp : translate S names p with
    | none => simp [translate, hp] at ht
    | some a =>
      simp [translate, hp] at ht
      subst result
      exact not_congr (ih names M t ρ g a hc hp)
  | imp p q ip iq =>
    intro names M t ρ g result hc ht
    cases hp : translate S names p with
    | none => simp [translate, hp] at ht
    | some a =>
      cases hq : translate S names q with
      | none => simp [translate, hp, hq] at ht
      | some b =>
        simp [translate, hp, hq] at ht
        subst result
        exact imp_congr (ip names M t ρ g a hc hp) (iq names M t ρ g b hc hq)
  | future p ih =>
    intro names M t ρ g result hc ht
    cases hp : translate S names p with
    | none => simp [translate, hp] at ht
    | some a =>
      simp [translate, hp] at ht
      subst result
      exact forall_congr' (fun u => imp_congr_right (fun _ => ih names M u ρ g a hc hp))
  | past p ih =>
    intro names M t ρ g result hc ht
    cases hp : translate S names p with
    | none => simp [translate, hp] at ht
    | some a =>
      simp [translate, hp] at ht
      subst result
      exact forall_congr' (fun u => imp_congr_right (fun _ => ih names M u ρ g a hc hp))

theorem scoped_substitution_semantics (replacement target : String) (p : Formula)
    (hf : FreeFor replacement target p) (names : List String) (M : Model S T D)
    (t : T) (ρ : String → D) (g : Fin names.length → D) (q : Form S names.length)
    (hc : Corresponds names ρ g) (wellScoped : translate S names (substitute replacement target p) = some q) :
    sat M t g q ↔ evaluate M t (update ρ target (ρ replacement)) p := by
  exact (correspondence (substitute replacement target p) names M t ρ g q hc wellScoped).symm.trans
    (substitution_semantics replacement target p hf M t ρ)

example (S : Sig) : closed S (.all "x" (.existsNow "x")) =
    some (.all (.atom (.ex (.var 0)))) := rfl

example (S : Sig) : closed S (.all "x" (.all "x" (.existsNow "x"))) =
    some (.all (.all (.atom (.ex (.var 0))))) := rfl

example (S : Sig) : closed S (.all "x" (.existsNow "y")) = none := rfl

example (S : Sig) : closed S (.conj (.all "x" (.existsNow "x")) (.all "y" (.existsNow "y"))) =
    some (ERL.Logic.conj (.all (.atom (.ex (.var 0)))) (.all (.atom (.ex (.var 0))))) := rfl

example (S : Sig) : closed S (.conj (.all "x" (.existsNow "x")) (.existsNow "y")) = none := rfl

example (S : Sig) : closed S (.neg (.all "x" (.existsNow "x"))) =
    some (.neg (.all (.atom (.ex (.var 0))))) := rfl
example (S : Sig) : closed S (.all "x" (.imp (.existsNow "x") (.existsNow "x"))) =
    some (.all (.imp (.atom (.ex (.var 0))) (.atom (.ex (.var 0))))) := rfl
example (S : Sig) : closed S (.neg (.existsNow "unbound")) = none := rfl

example (S : Sig) : closed S (.all "x" (.future (.existsNow "x"))) =
    some (.all (.future (.atom (.ex (.var 0))))) := rfl
example (S : Sig) : closed S (.all "x" (.past (.existsNow "x"))) =
    some (.all (.past (.atom (.ex (.var 0))))) := rfl
example (S : Sig) : closed S (.future (.existsNow "unbound")) = none := rfl

end ERL.Logic.Named
