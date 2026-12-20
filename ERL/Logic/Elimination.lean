import ERL.Logic.Frames

/- Phase 0 I-06, ERL I Proposition 6, p. 17. Elimination for the
   all-domain categorical restriction. The guarded token statement is
   categorical_formula in Frames. -/
namespace ERL.Logic.Elimination

def noRAtom : Atom S n → Prop
  | .real _ => False
  | _ => True

def noR : Form S n → Prop
  | .atom a => noRAtom a
  | .neg p => noR p
  | .imp p q => noR p ∧ noR q
  | .all p => noR p
  | .future p | .past p => noR p

def elimAtom : Atom S n → Form S n
  | .real a => disj (.atom (.ex a)) (P (.atom (.ex a)))
  | a => .atom a

def elim : Form S n → Form S n
  | .atom a => elimAtom a
  | .neg p => .neg (elim p)
  | .imp p q => .imp (elim p) (elim q)
  | .all p => .all (elim p)
  | .future p => .future (elim p)
  | .past p => .past (elim p)

theorem elimAtom_noR (a : Atom S n) : noR (elimAtom a) := by
  cases a <;> simp [elimAtom, noR, noRAtom, disj, P]

theorem elim_noR (p : Form S n) : noR (elim p) := by
  induction p with
  | atom a => exact elimAtom_noR a
  | neg p ih => exact ih
  | imp p q ip iq => exact ⟨ip, iq⟩
  | all p ih => exact ih
  | future p ih => exact ih
  | past p ih => exact ih

theorem elimAtom_sat (M : Model S T D) (hc : Categorical M (fun _ => True))
    (a : Atom S n) (t : T) (g : Fin n → D) :
    sat M t g (elimAtom a) ↔ atomVal M t g a := by
  cases a with
  | eq a b => rfl
  | ex a => rfl
  | rel r ts => rfl
  | real a =>
    change sat M t g (disj (.atom (.ex a)) (P (.atom (.ex a)))) ↔ M.R t (val M g a)
    rw [sat_disj, sat_P]
    exact (hc t (val M g a) trivial).symm

theorem elim_sat (M : Model S T D) (hc : Categorical M (fun _ => True))
    (p : Form S n) : ∀ t g, sat M t g (elim p) ↔ sat M t g p := by
  induction p with
  | atom a => exact fun t g => elimAtom_sat M hc a t g
  | neg p ih => exact fun t g => not_congr (ih t g)
  | imp p q ip iq => exact fun t g => imp_congr (ip t g) (iq t g)
  | all p ih => exact fun t g => forall_congr' (fun d => ih t (Fin.cases d g))
  | future p ih => exact fun t g => forall_congr' (fun s => imp_congr_right (fun _ => ih s g))
  | past p ih => exact fun t g => forall_congr' (fun s => imp_congr_right (fun _ => ih s g))

end ERL.Logic.Elimination
