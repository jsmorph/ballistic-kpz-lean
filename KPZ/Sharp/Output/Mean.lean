module

public import KPZ.Sharp.Output.Boundary

@[expose] public section

namespace KPZ.Sharp.Output

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower

namespace Route

variable {g : Grid} {c : Setup} {b : ℝ} (r : Route g c b) {ω η : Inputs}
  {i j : ℤ} {v : Vertex} {p : List Vertex} {q : ℝ}
  {K : Inputs → ℝ}

def debit (ω : Inputs) := r.trip (cut c) c.f.layers ω / c.β +
  r.boundary (later c 1 ω) - r.boundary ω

def Cheap (K : Inputs → ℝ) :=
  ∀ᵐ ω ∂inputs c.Λ, r.groups.active ω → ∀ ε : ℝ, 0 < ε →
    Spend g c b ω (r.m ω) (r.stop ω)
      ((∑ n ∈ Finset.range (r.groups.size ω), K (later c n ω))+ε)

theorem scaled_regular :
    Regular c.Λ (fun ω => r.trip (cut c) c.f.layers ω/c.β) := by
  have h := r.trip_regular (cut c) c.f.layers
  exact ⟨h.meas.div_const _,h.int.div_const _⟩

theorem debit_regular : Regular c.Λ r.debit :=
  (r.scaled_regular.add (regular_later r.boundary_regular 1)).sub r.boundary_regular

theorem debit_mean :
    (∫ ω, r.debit ω ∂inputs c.Λ) = (∫ ω, r.trip (cut c) c.f.layers ω ∂inputs c.Λ)/c.β := by
  have hb := r.boundary_regular
  have hl := regular_later hb 1
  have hi : Integrable (fun ω => r.trip (cut c) c.f.layers ω/c.β +
      r.boundary (later c 1 ω)) (inputs c.Λ) := r.scaled_regular.int.add hl.int
  unfold debit
  rw [integral_sub hi hb.int,
    integral_add r.scaled_regular.int hl.int,later_mean c 1 hb.meas,
    add_sub_cancel_right,integral_div]

theorem debit_sum (ω : Inputs) (n : ℕ) :
    (∑ j ∈ Finset.range n, r.debit (later c j ω)) =
      r.trip (cut c) (n*c.f.layers) ω / c.β +
        r.boundary (later c n ω)-r.boundary ω := by
  induction n with
  | zero => simp [trip]
  | succ n ih =>
    have he : r.trip (cut c) ((n+1)*c.f.layers) ω =
        r.trip (cut c) (n*c.f.layers) ω + r.trip (cut c) c.f.layers (later c n ω) := by
      rw [Nat.succ_mul,← r.trip_shift]
      simp only [trip,slot_eq,travel_add,Nat.cast_mul]
    rw [Finset.sum_range_succ,ih,Nat.cast_succ,debit,later_add,add_comm 1,he,add_div]
    ring

theorem comparison (hk : Regular c.Λ K) (h : r.Cheap K) :
    (∫ ω, r.debit ω ∂inputs c.Λ) ≤ ∫ ω, K ω ∂inputs c.Λ := by
  rw [← sub_nonpos,← integral_sub r.debit_regular.int hk.int]
  refine r.groups.integral_le_zero (r.debit_regular.sub hk) ?_
  filter_upwards [h] with ω hw
  intro ha
  simp only [Finset.sum_sub_distrib,sub_nonpos]
  rw [r.debit_sum]
  apply le_trans (r.boundary_le ha)
  exact le_of_forall_pos_le_add (fun ε he => r.cost_le (hw ha _ he))

theorem mean_le (hk : Regular c.Λ K) (h : r.Cheap K) :
    r.rule.mean c.Λ ≤ (batch:ℝ)*c.β*(∫ ω, K ω ∂inputs c.Λ) := by
  have he := r.comparison hk h
  rw [r.debit_mean,div_le_iff₀ c.positive] at he
  rw [r.rule_mean (cut c),mul_assoc,mul_comm c.β]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

end Route

end
end KPZ.Sharp.Output
