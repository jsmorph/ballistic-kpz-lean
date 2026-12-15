module

public import KPZ.Response.SavingBin
public import KPZ.Fields.Dyadic

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

namespace Force

open Fields

variable {t K : ℝ≥0} {a C q p H : ℝ}

theorem two_legs {j : ℤ} (ht : 0 < t) (hK : 1 ≤ K) (ha : 0 < a)
    (hq : 0 < q) (hc : 2*C/a * beta (t/K) ≤ beta t)
    (hs : q ≤ (clocks t).real (reachesCell (cellSize (t/K)) j (speed*t+a*beta t)))
    (he : 1/2 ≤ (clocks (t/K)).real (allPairs
      (cell (cellSize (t/K)) j) (cell (cellSize (t/K)) j) (speed*(t/K:ℝ≥0)-C*beta (t/K)))) :
    (q*(1/2))^2 ≤ (clocks (t+t/K+(t+t/K))).real
      (reach 0 0 (speed*(t+t/K+(t+t/K):ℝ≥0)+a*beta t)) := by
  have ht' := div_pos ht (zero_lt_one.trans_le hK)
  have hh : speed*(t+t/K:ℝ≥0) + (a/2)*beta t ≤
      speed*t + a*beta t + (speed*(t/K:ℝ≥0)-C*beta (t/K)) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ha] at hc
    rw [NNReal.coe_add]
    linarith only [hc]
  have h₁ := anchor (cellSize_pos ht') hq.le hs he hh
  rw [sq]
  apply compose (by positivity) (by positivity) h₁ (h₁.trans (reverse _ _ _ _))
  rw [NNReal.coe_add]
  linarith

theorem base_gain (hg : BetaGrowth) (hk : LocalKernel 0.99) :
    ∃ a p : ℝ, 0 < a ∧ 0 < p ∧ ∀ᶠ t : ℝ≥0 in atTop,
      p ≤ (clocks t).real (reach 0 0 (speed*t+a*beta t)) := by
  obtain ⟨a,p,ha,hp,hs⟩ := positive_saving hg (hk.estimates_of_fixed.finite_pressure hg)
  obtain ⟨C,_,he⟩ := cheap_cell hk
  obtain ⟨K,hK,hc⟩ := beta_short hg (2*C/a)
  obtain ⟨q,hq,hq'⟩ := savings_bin hk.estimates_of_fixed ha hp hK hs
  let V := 1+1/K+(1+1/K)
  have hV : 1 ≤ V := (le_add_of_nonneg_right (by positivity : 0 ≤ (1:ℝ≥0)/K)).trans
    (le_add_of_nonneg_right (by positivity))
  have hV' : (V:ℝ) ≤ 4 := by
    have h : 1/(K:ℝ) ≤ 1 := (div_le_one (NNReal.coe_pos.mpr
      (zero_lt_one.trans_le hK))).mpr (by exact_mod_cast hK)
    simp only [V,NNReal.coe_add,NNReal.coe_div,NNReal.coe_one]
    linarith only [h]
  have ht : Tendsto (fun t : ℝ≥0 => t/V) atTop atTop :=
    tendsto_id.atTop_div_const (zero_lt_one.trans_le hV)
  have ht' := ht.atTop_div_const (zero_lt_one.trans_le hK)
  refine ⟨a/4,(q*(1/2))^2,by positivity,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,ht.eventually hc,ht.eventually hq',ht'.eventually he]
    with t ht hc hq' he
  obtain ⟨j,hj⟩ := hq'
  have hu := div_pos ht (zero_lt_one.trans_le hV)
  have h := two_legs hu hK ha hq hc hj (he j)
  have eq : t/V + t/V/K + (t/V + t/V/K) = t := by
    calc
      _ = V*(t/V) := by unfold V; ring
      _ = t := mul_div_cancel₀ _ (zero_lt_one.trans_le hV).ne'
  rw [eq] at h
  have hb := (beta_div ht hV).trans (mul_le_mul_of_nonneg_right hV' (beta_pos _).le)
  refine h.trans (measureReal_mono ?_)
  intro ω hω
  exact reach_mono hω (by linarith only [mul_le_mul_of_nonneg_left hb ha.le])

theorem repeat_gain (hp : 0 ≤ p) (h : p ≤ (clocks t).real (reach 0 0 (speed*t+H))) (n : ℕ) :
    p^(2^n) ≤ (clocks (dyadic t n)).real (reach 0 0 (speed*(dyadic t n:ℝ)+2^n*H)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [dyadic_succ,pow_succ (2:ℕ),pow_mul,sq]
    apply compose (by positivity) (by positivity) ih ih
    rw [NNReal.coe_add,pow_succ]
    linarith

theorem comparison (ha : AngularContraction) {D : ℝ} (hD : 0 < D) :
    ∃ n : ℕ, ∀ᶠ t : ℝ≥0 in atTop,
      D*angularWidth t ≤ angularWidth (t/2^n) ∧
      D*beta t ≤ 2^n*beta (t/2^n) := by
  obtain ⟨r,hr,hr',h⟩ := ha.geometric
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul 2
  rw [mul_zero] at hz
  obtain ⟨n,hn⟩ := (hz.eventually (gt_mem_nhds (one_div_pos.mpr hD))).exists
  change 2*r^n < 1/D at hn
  rw [lt_div_iff₀' hD] at hn
  have ht : Tendsto (fun t : ℝ≥0 => t/2^n) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  refine ⟨n,?_⟩
  filter_upwards [ht.eventually h,eventually_gt_atTop 0] with t h ht
  obtain ⟨h₁,h₂⟩ := h n
  have he : dyadic (t/2^n) n = t := mul_div_cancel₀ _ (by positivity : (2:ℝ≥0)^n ≠ 0)
  rw [he] at h₁ h₂
  have hp := NNReal.coe_pos.mpr ht
  constructor
  · apply (mul_le_mul_of_nonneg_left h₁ hD.le).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (angularWidth_pos (by positivity)).le hn.le
  · have hh : D*(beta t/(t:ℝ)) ≤ beta (t/2^n)/(t/2^n:ℝ≥0) :=
      (mul_le_mul_of_nonneg_left h₂ hD.le).trans (by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (div_nonneg (beta_pos _).le
        (by positivity)) hn.le)
    rw [← mul_div_assoc,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_ofNat,
      div_div_eq_mul_div,div_le_div_iff_of_pos_right hp,mul_comm (beta _)] at hh
    exact hh

/-- A vertical saving of any fixed multiple of the fluctuation scale
has uniformly positive probability at large times. -/
theorem vertical (hg : BetaGrowth) (hk : LocalKernel 0.99) (ha : AngularContraction)
    (hH : 0 < H) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ t : ℝ≥0 in atTop,
      p ≤ (clocks t).real (reach 0 0 (speed*t + H*beta t)) := by
  obtain ⟨a,p,h₁,hp,h⟩ := base_gain hg hk
  obtain ⟨n,hn⟩ := comparison ha (div_pos hH h₁)
  have ht : Tendsto (fun t : ℝ≥0 => t/2^n) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  refine ⟨p^(2^n),by positivity,?_⟩
  filter_upwards [hn,ht.eventually h] with t he h
  have hh := repeat_gain hp.le h n
  rw [show dyadic (t/2^n) n = t from mul_div_cancel₀ _ (by positivity : (2:ℝ≥0)^n ≠ 0)] at hh
  have h₂ := he.2
  rw [div_mul_eq_mul_div,div_le_iff₀ h₁] at h₂
  exact hh.trans (measureReal_mono fun _ hω => reach_mono hω (by linarith only [h₂]))

end Force

end Response

end
end KPZ
