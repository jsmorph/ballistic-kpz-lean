module

public import KPZ.Tests.Strategy

@[expose] public section

namespace KPZ.Tests

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction ProbabilityTheory

namespace Strategy

variable {c : Setup} {P t r s d : ℕ}
  (a : Strategy c P t r) (b : Strategy c P s d)

theorem next_j : IdentDistrib (adapt c t a.j b.j) b.j (inputs c.Λ) (inputs c.Λ) :=
  a.ident (b.uj.mono Set.inter_subset_left) b.mj

theorem next_real : IdentDistrib (fun ω => ((adapt c t a.j b.j ω:ℤ):ℝ))
    (fun ω => (b.j ω:ℝ)) (inputs c.Λ) (inputs c.Λ) :=
  (a.next_j b).comp (measurable_of_countable (fun j : ℤ => (j:ℝ)))

theorem next_q : IdentDistrib (adapt c t a.j b.q) b.q (inputs c.Λ) (inputs c.Λ) :=
  a.ident (b.uq.mono Set.inter_subset_left) b.mq

theorem next_e : IdentDistrib (adapt c t a.j b.e) b.e (inputs c.Λ) (inputs c.Λ) :=
  a.ident b.ue b.me

theorem advance (ω : Inputs) :
    Travel c P ω (finish t (a.j ω)) (finish (t+s) (a.j ω+adapt c t a.j b.j ω))
      (adapt c t a.j b.q ω+adapt c t a.j b.e ω) (c.square (finish t (a.j ω)) (d+31009)) := by
  rw [finish_add]
  exact (b.path _).move

def append : Strategy c P (t+s) (r+d) where
  j := fun ω => a.j ω + adapt c t a.j b.j ω
  q := fun ω => a.q ω + adapt c t a.j b.q ω
  e := fun ω => a.e ω + adapt c t a.j b.e ω
  mj := a.mj.add (adapt_measurable _ _ a.mj b.mj)
  mq := a.mq.add (adapt_measurable _ _ a.mj b.mq)
  me := a.me.add (adapt_measurable _ _ a.mj b.me)
  uj := fun ω η h => congrArg₂ (·+·)
    (a.uj.mono (period_mono (Nat.le_add_right t s)) ω η h) (adapt_period a.uj b.uj ω η h)
  uq := fun ω η h => congrArg₂ (·+·)
    (a.uq.mono (period_mono (Nat.le_add_right t s)) ω η h) (adapt_period a.uj b.uq ω η h)
  ue := fun ω η h => congrArg₂ (·+·) (a.ue ω η h)
    (adapt_after (a.uj.mono Set.inter_subset_left) b.ue t ω η h)
  iq := a.iq.add ((a.next_q b).integrable_iff.mpr b.iq)
  ie := a.ie.add ((a.next_e b).integrable_iff.mpr b.ie)
  nonneg := fun ω => add_nonneg (a.nonneg ω) (b.nonneg _)
  time := Nat.add_le_add a.time b.time
  bound := fun ω => by
    rw [Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (a.bound ω) (b.bound _))
  path := fun ω => by
    rw [add_add_add_comm,add_assoc r d]
    exact ((a.path ω).mono le_rfl (Setup.square_mono (by omega))).append
      ((a.advance b ω).mono le_rfl (square_add c (a.near ω)))

theorem append_meanJ : (a.append b).meanJ = a.meanJ + b.meanJ := by
  simp only [meanJ,append,Int.cast_add]
  rw [integral_add a.ij ((a.next_real b).integrable_iff.mpr b.ij),(a.next_real b).integral_eq]

theorem append_meanQ : (a.append b).meanQ = a.meanQ + b.meanQ := by
  simp only [meanQ,append]
  rw [integral_add a.iq ((a.next_q b).integrable_iff.mpr b.iq),(a.next_q b).integral_eq]

theorem append_meanE : (a.append b).meanE = a.meanE + b.meanE := by
  simp only [meanE,append]
  rw [integral_add a.ie ((a.next_e b).integrable_iff.mpr b.ie),(a.next_e b).integral_eq]

def runs : (m : ℕ) → Strategy c P (t*m) (r*m)
  | 0 => empty c P
  | m+1 => (runs m).append a

theorem runs_meanJ (m : ℕ) : (a.runs m).meanJ = m*a.meanJ := by
  induction m with
  | zero => simp [runs,empty,meanJ]
  | succ m ih => rw [runs,append_meanJ,ih,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

theorem runs_meanQ (m : ℕ) : (a.runs m).meanQ = m*a.meanQ := by
  induction m with
  | zero => simp [runs,empty,meanQ]
  | succ m ih => rw [runs,append_meanQ,ih,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

theorem runs_meanE (m : ℕ) : (a.runs m).meanE = m*a.meanE := by
  induction m with
  | zero => simp [runs,empty,meanE]
  | succ m ih => rw [runs,append_meanE,ih,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

theorem runs_successor (m : ℕ) :
    (a.runs (m+1)).j = fun ω => (a.runs m).j ω+adapt c (t*m) (a.runs m).j a.j ω := rfl

theorem runs_step (m : ℕ) (ω : Inputs) :
    Travel c P ω (finish (t*m) ((a.runs m).j ω))
      (finish (t*(m+1)) ((a.runs (m+1)).j ω))
      (adapt c (t*m) (a.runs m).j a.q ω + adapt c (t*m) (a.runs m).j a.e ω)
      (c.square (finish (t*m) ((a.runs m).j ω)) (r+31009)) :=
  (a.runs m).advance a ω

end Strategy

end
end KPZ.Tests
