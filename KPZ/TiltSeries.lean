module

public import KPZ.EdgeGap
public import KPZ.Series

@[expose] public section

namespace KPZ

open MeasureTheory Real Filter Topology
open scoped NNReal ENNReal
noncomputable section

def pointWeight (p z : ℝ) (i : ℤ × ℕ) : Slice → ℝ :=
  {ω | (point i.1 i.2).arrived ω}.indicator (fun _ => exp (z * (i.2 + p*i.1)))

def decayWeight (c : ℝ) (i : ℤ × ℕ) :=
  exp (-(c*|(i.1 : ℝ)|)) * exp (-(c*i.2))

theorem decayWeight_summable {c : ℝ} (hc : 0 < c) : Summable (decayWeight c) := by
  have h := summable_geometric_of_lt_one (exp_pos (-c)).le (exp_lt_one_iff.mpr (by linarith))
  have hn : Summable (fun k : ℕ => exp (-(c*k))) := by simpa [← exp_nat_mul,mul_comm] using h
  exact (summable_exp_abs hc).mul_of_nonneg hn (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)

theorem pointWeight_estimate (p : ℝ) {z ε : ℝ} (hz : 0 ≤ z) (he : 0 < ε)
    (t : ℝ≥0) (i : ℤ × ℕ) :
    (∫ ω, pointWeight p z i ω ∂clocks t) ≤
      decayWeight (ε * (1+speed)⁻¹) i * exp ((exp (z*dual p + ε)-1)*t) := by
  obtain ⟨x,k⟩ := i
  let w := z*dual p + ε
  have hw : 0 ≤ w := add_nonneg (mul_nonneg hz (dual_pos p).le) he.le
  have h := (point_reachable x k).early t hw
  have hP := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans
    (ENNReal.toReal_ofReal (exp_pos _).le).le
  unfold pointWeight decayWeight
  dsimp only
  rw [integral_indicator (point x k).measurable_arrived,setIntegral_const,smul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right hP (exp_pos _).le)
  rw [← exp_add,← exp_add,← exp_add]
  apply exp_monotone
  have h₁ := mul_le_mul_of_nonneg_left ((dual_bound p x (Nat.cast_nonneg k)).trans
    (mul_le_mul_of_nonneg_left (shape_le_mu x k) (dual_pos p).le)) hz
  have h₂ := mul_le_mul_of_nonneg_left ((shape_lower x (Nat.cast_nonneg k)).trans
    (shape_le_mu x k)) he.le
  change (exp w - 1)*t - w * mu x k + z * ((k : ℝ) + p*x) ≤ _
  unfold w
  linarith

theorem tilt_exponential (p : ℝ) {z ε : ℝ} (hz : 0 ≤ z) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0,
      (∫ ω, exp (z * tilted p 0 ω) ∂clocks t) ≤ C * exp ((exp (z*dual p + ε)-1)*t) := by
  let c := ε * (1+speed)⁻¹
  have hc : 0 < c := by have := speed_pos; unfold c; positivity
  have hs := decayWeight_summable hc
  have hp : 0 < ∑' i, decayWeight c i := hs.tsum_pos
    (fun _ => by unfold decayWeight; positivity) (0,0) (by unfold decayWeight; positivity)
  refine ⟨_,hp,?_⟩
  intro t
  rw [← tsum_mul_right]
  apply integral_le_series (g := pointWeight p z)
    (tilted_exp_integrable _ _ _ hz) (fun _ => (exp_pos _).le)
    (fun i => (integrable_const _).indicator (point i.1 i.2).measurable_arrived)
    (fun i => Set.indicator_nonneg (fun _ _ => (exp_pos _).le)) (hs.mul_right _)
    (pointWeight_estimate p hz he t)
  filter_upwards [finite_depth t,clocks_consistent t] with ω hd hc'
  obtain ⟨B,w,hw,e⟩ := (hd 0).tilted_attained hc' p
  have hm : (point (disp w) (score w)).arrived ω := ⟨B,w,hw,rfl,le_rfl⟩
  refine ⟨(disp w,score w),?_⟩
  rw [pointWeight,Set.indicator_of_mem hm,e]
  exact le_rfl

theorem tiltSpeed_le_dual (p : ℝ) : tiltSpeed p ≤ dual p := by
  have hp := dual_pos p
  have h : ∀ z : ℝ, 0 < z → z * tiltSpeed p ≤ exp (z*dual p) - 1 := by
    intro z hz
    have he := (((tendsto_id (α := ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := 0))).const_add (z * dual p)).rexp.sub_const 1
    rw [add_zero] at he
    apply ge_of_tendsto he
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨C,hC,hbound⟩ := tilt_exponential p hz.le hε
    exact tiltSpeed_of_exp p hz.le hC hbound
  apply le_of_forall_pos_le_add
  intro ε hε
  let z := min (1 / dual p) (ε / dual p ^ 2)
  have hz : 0 < z := by unfold z; positivity
  have h₁ : z*dual p ≤ 1 := (le_div_iff₀ hp).mp (min_le_left _ _)
  have h₂ : z*dual p ^ 2 ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hb := (h z hz).trans (Target.exp_quadratic (by rw [abs_of_nonneg (by positivity)]; exact h₁))
  apply le_of_mul_le_mul_left _ hz
  linarith [mul_le_mul_of_nonneg_left h₂ hz.le]

theorem tiltSpeed_eq (p : ℝ) : tiltSpeed p = dual p :=
  le_antisymm (tiltSpeed_le_dual p) (dual_le_tiltSpeed p)

theorem tiltSpeed_max (p : ℝ) :
    IsGreatest ((fun a => profile a + p*a) '' Set.Icc (-1 : ℝ) 1) (tiltSpeed p) := by
  rw [tiltSpeed_eq]
  exact dual_isGreatest p

end
end KPZ
