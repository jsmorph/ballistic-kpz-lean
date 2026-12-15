module

public import KPZ.RoadLower.RouteSum

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α a b c p q s t u : ℝ} {i j k m n r N R Λ : ℕ}
  {x y z w : ℤ} {D : Box}

open Penalty Road Barrier

variable {h l : ℤ} {Z : Environment} {X : ℤ → ℤ} {B : Block n}

variable {θ C : ℝ} {d e l₀ : ℤ}
open scoped Classical

open ProbabilityTheory
variable {ω η : Inputs}

def time (h : ℤ) (m k : ℕ) := h + ↑(k*m)

@[simp] theorem time_zero (h : ℤ) (m : ℕ) : time h m 0 = h := by simp [time]
theorem time_succ (h : ℤ) (m k : ℕ) : time h m (k+1) = time h m k + m := by
  simp [time,add_mul,add_assoc]
theorem time_next (h : ℤ) (m k : ℕ) : time h m (k+1) = time (h+m) m k := by
  rw [time_succ,time,time]
  omega

def debit (Λ : ℕ) (θ c b : ℝ) (w : ℤ) (Z : Environment) (X : ℤ → ℤ) (h : ℤ) (m k : ℕ) :=
  ∑ i ∈ Finset.range k, penaltyMark Λ θ c b w Z X (time h m i) m

theorem debit_succ (Λ : ℕ) (θ c b : ℝ) (w : ℤ) (Z : Environment) (X : ℤ → ℤ)
    (h : ℤ) (m k : ℕ) :
    debit Λ θ c b w Z X h m (k+1) = debit Λ θ c b w Z X (h+m) m k +
      penaltyMark Λ θ c b w Z X h m := by
  simp only [debit,Finset.sum_range_succ',time_next,time_zero]

theorem debit_upper (Λ : ℕ) (θ c : ℝ) (hb : 0 ≤ b) (w : ℤ) (Z : Environment)
    (X : ℤ → ℤ) (h : ℤ) (m k : ℕ) :
    debit Λ θ c b w Z X h m k ≤ b*k := by
  have he : b*k = ∑ _i ∈ Finset.range k, b := by simp [mul_comm]
  rw [he]
  apply Finset.sum_le_sum
  intro i _
  unfold penaltyMark
  split <;> first | assumption | exact le_rfl

theorem tail_factor (hp : Paid D ω.1 X h r) (hw : 0 < w) (Λ : ℕ) (θ : ℝ) :
    factor (-(θ*travel Λ ω.1 X h r)/3) ≤ tailMark Λ θ w (X h/w) (view D h r ω) := by
  by_cases ht : 0 ≤ θ*travel Λ ω.1 X h r
  · apply le_trans _ (le_add_of_nonneg_right zero_le)
    simpa using factor_mono (by linarith : -(θ*travel Λ ω.1 X h r)/3 ≤ 0)
  have hh := paid_weight (h := h) (Nat.zero_le r) le_rfl (hp.part (by omega) (by omega))
    (by simpa using cell_index hw (X h) : X (h+0) ∈ cell w (X h / w))
    (Set.mem_univ _) Λ θ
  rw [Nat.cast_zero,add_zero,Nat.sub_zero] at hh
  exact (factor_mono (by linarith)).trans (hh.trans (le_add_of_nonneg_left zero_le))

theorem route_lower (hp : Paid D ω.1 X h (k*m+r)) (hw : 0 < w) (hc : 0 < c)
    (Λ : ℕ) (θ b : ℝ) :
    factor ((debit Λ θ c b w ω.1 X h m k - θ*travel Λ ω.1 X h (k*m+r))/3) ≤
      routeSum Λ m r D θ c w k h (X h/w) ω := by
  induction k generalizing h with
  | zero =>
    simp only [debit,Finset.range_zero,Finset.sum_empty,zero_sub,zero_mul,zero_add,routeSum] at *
    exact tail_factor hp hw Λ θ
  | succ k ih =>
    have hn : (k+1)*m+r = m+(k*m+r) := by rw [Nat.succ_mul];omega
    rw [hn] at hp
    have ha := mark_bound (hp.part (m := m) le_rfl (by omega)) hw hc Λ θ b
    have ht := ih (hp.part (l := h+m) (by omega) (by omega))
    rw [routeSum,debit_succ,hn,travel_add]
    apply le_trans _ (mul_le_mul_right
      (le_tsum (fun e => factor (-(c/3*gap (X h/w) e))*
        routeSum Λ m r D θ c w k (h+m) e ω) (X (h+m)/w)) _)
    apply le_trans _ (mul_le_mul' ha (mul_le_mul_right ht _))
    rw [← factor_add,← factor_add]
    exact factor_mono (by linarith)


theorem gap_start (hw : 0 < w) (hx : |(x:ℝ)| ≤ t*w) : gap 0 (x/w) ≤ t+1 := by
  have h := cell_index hw x
  have h₁ : (↑(x/w:ℤ):ℝ)*w ≤ x := by exact_mod_cast h.1
  have h₂ : (x:ℝ) < ((↑(x/w:ℤ):ℝ)+1)*w := by exact_mod_cast h.2
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  rw [gap,Int.cast_zero,sub_zero,abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ hw' <;> linarith only [h₁,h₂,hl,hu,hw']

theorem debit_bound (hp : Paid D ω.1 X h (k*m+r)) (hw : 0 < w) (hc : 0 < c)
    (hx : |(X h:ℝ)| ≤ t*w)
    (hf : RoadLower.partition Λ m r D θ c w k h ω ≠ ∞) (b u : ℝ) :
    debit Λ θ c b w ω.1 X h m k ≤ θ*travel Λ ω.1 X h (k*m+r) +
      3*(t+1+u + (factor (-u)*RoadLower.partition Λ m r D θ c w k h ω).toReal) := by
  let d := debit Λ θ c b w ω.1 X h m k
  let p := travel Λ ω.1 X h (k*m+r)
  have hh : factor (-(u+gap 0 (X h/w))+(d-θ*p)/3) ≤
      factor (-u)*RoadLower.partition Λ m r D θ c w k h ω := by
    rw [neg_add,add_assoc,factor_add,factor_add]
    exact mul_le_mul_right ((mul_le_mul_right (route_lower hp hw hc Λ θ b) _).trans
      (le_tsum (fun e => factor (-gap 0 e)*routeSum Λ m r D θ c w k h e ω) (X h/w))) _
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hh
  rw [factor,ENNReal.toReal_ofReal (exp_pos _).le] at hu
  have h₁ := (add_one_le_exp _).trans hu
  unfold d p at h₁
  unfold factor
  linarith only [h₁,gap_start hw hx]

end
end KPZ.RoadLower
