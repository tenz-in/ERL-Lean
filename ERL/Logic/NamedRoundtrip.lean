import ERL.Logic.Named

/- Preparatory context lemma for the scoped-to-named translation. -/
namespace ERL.Logic.Named

def nameBound : List String → Nat
  | [] => 0
  | x :: xs => x.length + nameBound xs

theorem length_le_bound (names : List String) {x : String} (h : x ∈ names) :
    x.length ≤ nameBound names := by
  induction names with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp [nameBound]
    · have := ih h
      simp only [nameBound]
      omega

def fresh (names : List String) : String := ⟨List.replicate (nameBound names + 1) 'a'⟩

theorem fresh_not_mem (names : List String) : fresh names ∉ names := by
  intro h
  have hb := length_le_bound names h
  simp [fresh, String.length] at hb
  omega

theorem resolve_get (names : List String) (distinct : names.Nodup)
    (i : Fin names.length) : resolve (names.get i) names = some i := by
  induction names with
  | nil => exact Fin.elim0 i
  | cons name names ih =>
    have hn := (List.nodup_cons.mp distinct)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [resolve]
    · have hne : names.get j ≠ name := fun h => hn.1 (h ▸ names.get_mem j)
      change (if names.get j = name then _ else _) = _
      rw [if_neg hne]
      change Option.map Fin.succ (resolve (names.get j) names) = some j.succ
      rw [ih hn.2 j]
      rfl

/-- The scoped fragment contains E on variables and the covered connectives. -/
inductive Scoped : Nat → Type where
  | ex : Fin n → Scoped n
  | neg : Scoped n → Scoped n
  | imp : Scoped n → Scoped n → Scoped n
  | all : Scoped (n+1) → Scoped n
  | future : Scoped n → Scoped n
  | past : Scoped n → Scoped n

def embed (S : ERL.Logic.Sig) : Scoped n → ERL.Logic.Form S n
  | .ex i => .atom (.ex (.var i))
  | .neg p => .neg (embed S p)
  | .imp p q => .imp (embed S p) (embed S q)
  | .all p => .all (embed S p)
  | .future p => .future (embed S p)
  | .past p => .past (embed S p)

def toNamed : (p : Scoped n) → (names : List String) → names.length = n → Formula
  | .ex i, names, h => .existsNow (names.get (h ▸ i))
  | .neg p, names, h => .neg (toNamed p names h)
  | .imp p q, names, h => .imp (toNamed p names h) (toNamed q names h)
  | .all p, names, h => .all (fresh names) (toNamed p (fresh names :: names) (by simp [h]))
  | .future p, names, h => .future (toNamed p names h)
  | .past p, names, h => .past (toNamed p names h)

theorem roundtrip (S : ERL.Logic.Sig) (p : Scoped n) :
    ∀ (names : List String) (h : names.length = n), names.Nodup →
      translate S names (toNamed p names h) = some (h ▸ embed S p) := by
  induction p with
  | ex i =>
    intro names h hn
    cases h
    change Option.map (fun j => ERL.Logic.Form.atom (ERL.Logic.Atom.ex (ERL.Logic.Term.var j)))
      (resolve (names.get i) names) = _
    rw [resolve_get names hn i]
    rfl
  | neg p ih =>
    intro names h hn; cases h
    simp [toNamed, translate, ih names rfl hn, embed]
  | imp p q ip iq =>
    intro names h hn; cases h
    simp [toNamed, translate, ip names rfl hn, iq names rfl hn, embed]
  | all p ih =>
    intro names h hn; cases h
    have hd : (fresh names :: names).Nodup := List.nodup_cons.mpr ⟨fresh_not_mem names, hn⟩
    simpa [toNamed, translate, embed] using ih (fresh names :: names) rfl hd
  | future p ih =>
    intro names h hn; cases h
    simp [toNamed, translate, ih names rfl hn, embed]
  | past p ih =>
    intro names h hn; cases h
    simp [toNamed, translate, ih names rfl hn, embed]

example (S : ERL.Logic.Sig) :
    translate S [] (toNamed (.all (.all (.imp (.ex 1) (.ex 0)))) [] rfl) =
      some (.all (.all (.imp (.atom (.ex (.var 1))) (.atom (.ex (.var 0)))))) := rfl

example (S : ERL.Logic.Sig) :
    translate S [] (toNamed (.all (.future (.past (.ex 0)))) [] rfl) =
      some (.all (.future (.past (.atom (.ex (.var 0)))))) := rfl

end ERL.Logic.Named

