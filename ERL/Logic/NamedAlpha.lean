import ERL.Logic.Named

/- Structural comparison uses paired contexts, with nearest binders first. -/
namespace ERL.Logic.Named

def leftNames (context : List (String × String)) := context.map Prod.fst
def rightNames (context : List (String × String)) := context.map Prod.snd
def position (name : String) (names : List String) : Option Nat :=
  (resolve name names).map Fin.val

inductive Alpha : List (String × String) → Formula → Formula → Prop where
  | atom {c x y i} : position x (leftNames c) = some i →
      position y (rightNames c) = some i → Alpha c (.existsNow x) (.existsNow y)
  | all {c x y p q} : Alpha ((x,y) :: c) p q → Alpha c (.all x p) (.all y q)
  | conj {c p q r s} : Alpha c p r → Alpha c q s → Alpha c (.conj p q) (.conj r s)
  | neg {c p q} : Alpha c p q → Alpha c (.neg p) (.neg q)
  | imp {c p q r s} : Alpha c p r → Alpha c q s → Alpha c (.imp p q) (.imp r s)
  | future {c p q} : Alpha c p q → Alpha c (.future p) (.future q)
  | past {c p q} : Alpha c p q → Alpha c (.past p) (.past q)

/- The primitive fragment excludes conjunction at every depth because its
   scoped encoding collides with a negation and implication expression. -/
inductive Primitive : Formula → Prop where
  | atom (x) : Primitive (.existsNow x)
  | all {x p} : Primitive p → Primitive (.all x p)
  | neg {p} : Primitive p → Primitive (.neg p)
  | imp {p q} : Primitive p → Primitive q → Primitive (.imp p q)
  | future {p} : Primitive p → Primitive (.future p)
  | past {p} : Primitive p → Primitive (.past p)

def collisionLeft : Formula := .all "x" (.conj (.existsNow "x") (.existsNow "x"))
def collisionRight : Formula := .all "x" (.neg (.imp (.existsNow "x") (.neg (.existsNow "x"))))

theorem collision_translates (S : ERL.Logic.Sig) :
    closed S collisionLeft = closed S collisionRight := rfl

theorem collision_not_alpha : ¬ Alpha [] collisionLeft collisionRight := by
  intro h
  cases h with | all h => cases h

theorem collision_left_nonprimitive : ¬ Primitive collisionLeft := by
  intro h
  cases h with | all h => cases h

theorem collision_right_primitive : Primitive collisionRight := by
  exact .all (.neg (.imp (.atom "x") (.neg (.atom "x"))))

example : Alpha [] (.all "x" (.existsNow "x")) (.all "y" (.existsNow "y")) := by
  apply Alpha.all
  apply Alpha.atom <;> rfl

example : ¬ Alpha [] (.all "x" (.all "y" (.existsNow "x")))
    (.all "x" (.all "x" (.existsNow "x"))) := by
  intro h
  cases h with
  | all h =>
    cases h with
    | all h =>
      cases h with
      | atom hl hr =>
        simp [position, leftNames, rightNames, resolve] at hl hr
        omega

universe u v

private theorem indexed_map {A : Nat → Type u} {B : Nat → Type v} (f : (n : Nat) → A n → B n)
    {n m : Nat} (h : n = m) {a : A n} {b : A m} (hab : HEq a b) :
    HEq (f n a) (f m b) := by
  cases h
  cases hab
  rfl

private theorem indexed_map₂ {A : Nat → Type u} {B : Nat → Type v} (f : (n : Nat) → A n → A n → B n)
    {n m : Nat} (h : n = m) {a a' : A n} {b b' : A m}
    (h₁ : HEq a b) (h₂ : HEq a' b') : HEq (f n a a') (f m b b') := by
  cases h
  cases h₁
  cases h₂
  rfl

private theorem finOption_heq {n m : Nat} (h : n = m)
    (a : Option (Fin n)) (b : Option (Fin m))
    (hv : a.map Fin.val = b.map Fin.val) : HEq a b := by
  cases h
  apply heq_of_eq
  cases a <;> cases b <;> simp_all
  exact Fin.ext hv

private theorem context_length (c : List (String × String)) :
    (leftNames c).length = (rightNames c).length := by
  simp [leftNames, rightNames]

private theorem translate_atom_heq (S : Sig) {c : List (String × String)} {x y : String}
    (h : position x (leftNames c) = position y (rightNames c)) :
    HEq (translate S (leftNames c) (.existsNow x))
      (translate S (rightNames c) (.existsNow y)) := by
  exact indexed_map (A := fun n => Option (Fin n))
    (fun _ a => a.map (fun i => Form.atom (.ex (.var i))))
    (context_length c) (finOption_heq (context_length c) _ _ h)

/- Structural alpha equivalence preserves the complete translation, including
   its failure status. The context lengths agree by construction. -/
theorem alpha_sound_heq (S : Sig) {c : List (String × String)} {p q : Formula}
    (h : Alpha c p q) :
    HEq (translate S (leftNames c) p) (translate S (rightNames c) q) := by
  induction h with
  | atom hl hr => exact translate_atom_heq S (hl.trans hr.symm)
  | all h ih =>
    exact indexed_map (A := fun n => Option (Form S (n+1)))
      (B := fun n => Option (Form S n))
      (fun _ a => a.map Form.all) (context_length _) ih
  | conj h₁ h₂ i₁ i₂ =>
    exact indexed_map₂ (A := fun n => Option (Form S n))
      (B := fun n => Option (Form S n)) (fun _ a b => do
      let x ← a
      let y ← b
      pure (ERL.Logic.conj x y)) (context_length _) i₁ i₂
  | neg h ih =>
    exact indexed_map (A := fun n => Option (Form S n))
      (B := fun n => Option (Form S n)) (fun _ a => a.map Form.neg) (context_length _) ih
  | imp h₁ h₂ i₁ i₂ =>
    exact indexed_map₂ (A := fun n => Option (Form S n))
      (B := fun n => Option (Form S n)) (fun _ a b => do
      let x ← a
      let y ← b
      pure (Form.imp x y)) (context_length _) i₁ i₂
  | future h ih =>
    exact indexed_map (A := fun n => Option (Form S n))
      (B := fun n => Option (Form S n)) (fun _ a => a.map Form.future) (context_length _) ih
  | past h ih =>
    exact indexed_map (A := fun n => Option (Form S n))
      (B := fun n => Option (Form S n)) (fun _ a => a.map Form.past) (context_length _) ih

/- The diagonal context gives both formulas the same outer names. Distinctness
   is not needed for soundness because position always selects the nearest name. -/
theorem alpha_sound (S : Sig) (names : List String) {p q : Formula}
    (h : Alpha (names.map (fun x => (x, x))) p q)
    {a b : Form S names.length}
    (hp : translate S names p = some a) (hq : translate S names q = some b) :
    a = b := by
  have hl : leftNames (names.map (fun x => (x, x))) = names := by
    simp [leftNames, List.map_map, Function.comp_def]
  have hr : rightNames (names.map (fun x => (x, x))) = names := by
    simp [rightNames, List.map_map, Function.comp_def]
  have hh := alpha_sound_heq S h
  rw [hl, hr] at hh
  rw [hp, hq] at hh
  exact Option.some.inj (eq_of_heq hh)

/- An index-independent view of the primitive scoped constructors. It records
   binding indices and keeps the constructors distinct. -/
private inductive Shape where
  | atom : Nat → Shape
  | all : Shape → Shape
  | neg : Shape → Shape
  | imp : Shape → Shape → Shape
  | future : Shape → Shape
  | past : Shape → Shape
  | other : Shape
  deriving DecidableEq

private def shapeForm : Form S n → Shape
  | .atom (.ex (.var i)) => .atom i.val
  | .atom _ => .other
  | .all p => .all (shapeForm p)
  | .neg p => .neg (shapeForm p)
  | .imp p q => .imp (shapeForm p) (shapeForm q)
  | .future p => .future (shapeForm p)
  | .past p => .past (shapeForm p)

private def shapeNamed (names : List String) : Formula → Option Shape
  | .existsNow x => (position x names).map Shape.atom
  | .all x p => (shapeNamed (x :: names) p).map Shape.all
  | .neg p => (shapeNamed names p).map Shape.neg
  | .imp p q => do
    let a ← shapeNamed names p
    let b ← shapeNamed names q
    pure (.imp a b)
  | .future p => (shapeNamed names p).map Shape.future
  | .past p => (shapeNamed names p).map Shape.past
  | .conj _ _ => none

private theorem shape_translate (S : Sig) {p : Formula} (hp : Primitive p)
    (names : List String) :
    (translate S names p).map shapeForm = shapeNamed names p := by
  induction hp generalizing names with
  | atom x =>
    simp [translate, shapeNamed, position, Option.map_map, Function.comp_def, shapeForm]
  | all hp ih =>
    simp [translate, shapeNamed, ← ih, Option.map_map, Function.comp_def, shapeForm]
  | neg hp ih =>
    simp [translate, shapeNamed, ← ih, Option.map_map, Function.comp_def, shapeForm]
  | imp hp hq ip iq =>
    simp only [translate, shapeNamed, ← ip, ← iq]
    cases translate S names _ <;> cases translate S names _ <;> rfl
  | future hp ih =>
    simp [translate, shapeNamed, ← ih, Option.map_map, Function.comp_def, shapeForm]
  | past hp ih =>
    simp [translate, shapeNamed, ← ih, Option.map_map, Function.comp_def, shapeForm]

private theorem alpha_of_shape {p q : Formula} (pp : Primitive p) (qq : Primitive q)
    (c : List (String × String)) {k : Shape}
    (hp : shapeNamed (leftNames c) p = some k)
    (hq : shapeNamed (rightNames c) q = some k) : Alpha c p q := by
  induction pp generalizing c q k with
  | atom x =>
    have hh : ∃ i, position x (leftNames c) = some i ∧ Shape.atom i = k :=
      Option.map_eq_some.mp hp
    rcases hh with ⟨i, hi, he⟩
    subst k
    cases qq <;> simp [shapeNamed, Option.map_eq_some, Option.bind_eq_some,
      Option.pure_def] at hq
    rename_i y
    exact .atom hi hq
  | all pp ih =>
    have hh : ∃ a, shapeNamed (_ :: leftNames c) _ = some a ∧ Shape.all a = k :=
      Option.map_eq_some.mp hp
    rcases hh with ⟨a, ha, he⟩
    subst k
    cases qq <;> simp [shapeNamed, Option.map_eq_some, Option.bind_eq_some,
      Option.pure_def] at hq
    apply Alpha.all
    apply ih <;> assumption
  | neg pp ih =>
    have hh : ∃ a, shapeNamed (leftNames c) _ = some a ∧ Shape.neg a = k :=
      Option.map_eq_some.mp hp
    rcases hh with ⟨a, ha, he⟩
    subst k
    cases qq <;> simp [shapeNamed, Option.map_eq_some, Option.bind_eq_some,
      Option.pure_def] at hq
    apply Alpha.neg
    apply ih <;> assumption
  | imp pp pq ip iq =>
    simp [shapeNamed, Option.bind_eq_some, Option.pure_def] at hp
    rcases hp with ⟨a, ha, b, hb, he⟩
    subst k
    cases qq <;> simp [shapeNamed, Option.map_eq_some, Option.bind_eq_some,
      Option.pure_def] at hq
    apply Alpha.imp
    · apply ip <;> first | assumption | exact hq.1
    · apply iq <;> first | assumption | exact hq.2
  | future pp ih =>
    have hh : ∃ a, shapeNamed (leftNames c) _ = some a ∧ Shape.future a = k :=
      Option.map_eq_some.mp hp
    rcases hh with ⟨a, ha, he⟩
    subst k
    cases qq <;> simp [shapeNamed, Option.map_eq_some, Option.bind_eq_some,
      Option.pure_def] at hq
    apply Alpha.future
    apply ih <;> assumption
  | past pp ih =>
    have hh : ∃ a, shapeNamed (leftNames c) _ = some a ∧ Shape.past a = k :=
      Option.map_eq_some.mp hp
    rcases hh with ⟨a, ha, he⟩
    subst k
    cases qq <;> simp [shapeNamed, Option.map_eq_some, Option.bind_eq_some,
      Option.pure_def] at hq
    apply Alpha.past
    apply ih <;> assumption

/- The primitive view distinguishes the scoped constructors and records the
   variable index. Paired contexts are extended together in alpha_of_shape. -/
theorem alpha_complete (S : Sig) (names : List String) (_distinct : names.Nodup)
    {p q : Formula} (pp : Primitive p) (qq : Primitive q)
    {a b : Form S names.length}
    (hp : translate S names p = some a) (hq : translate S names q = some b)
    (hab : a = b) : Alpha (names.map (fun x => (x, x))) p q := by
  have hl : leftNames (names.map (fun x => (x, x))) = names := by
    simp [leftNames, List.map_map, Function.comp_def]
  have hr : rightNames (names.map (fun x => (x, x))) = names := by
    simp [rightNames, List.map_map, Function.comp_def]
  apply alpha_of_shape pp qq
  · rw [hl, ← shape_translate S pp, hp]
    rfl
  · rw [hr, ← shape_translate S qq, hq, ← hab]
    rfl

end ERL.Logic.Named
