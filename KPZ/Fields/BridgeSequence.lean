module

public import KPZ.Fields.BridgeStep

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

variable {s t : ℝ≥0} {x : ℤ} {ρ : ℝ}

def panelTime (s t : ℝ≥0) (n : ℕ) := dyadic (t-2*s) n + s

def bridgeTime (s t : ℝ≥0) (n : ℕ) := panelTime s t n + s

def bridgeSpace (x : ℤ) (n : ℕ) := (2:ℤ)^n * |x|

theorem bridge_space_nonneg (x : ℤ) (n : ℕ) : 0 ≤ bridgeSpace x n := by
  unfold bridgeSpace
  positivity

theorem bridge_space_succ (x : ℤ) (n : ℕ) : bridgeSpace x (n+1) = 2 * bridgeSpace x n := by
  unfold bridgeSpace
  rw [pow_succ',mul_assoc]

theorem bridge_space_real (x : ℤ) (n : ℕ) :
    (bridgeSpace x n : ℝ) = 2^n * |(x : ℝ)| := by simp [bridgeSpace]

theorem bridge_base_le (hst : 4*s ≤ t) : 2*s ≤ t :=
  (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ≥0) ≤ 4) (by positivity : 0 ≤ s)).trans hst

theorem bridge_time_zero (hst : 4*s ≤ t) : bridgeTime s t 0 = t := by
  rw [bridgeTime,panelTime,dyadic_zero,add_assoc,← two_mul]
  exact tsub_add_cancel_of_le (bridge_base_le hst)

theorem bridge_time_succ (s t : ℝ≥0) (n : ℕ) :
    bridgeTime s t (n+1) = panelTime s t n + panelTime s t n := by
  rw [bridgeTime,panelTime,panelTime,dyadic_succ]
  ring

theorem bridge_time_real (hst : 4*s ≤ t) (n : ℕ) :
    (bridgeTime s t n : ℝ) = 2^n*((t : ℝ)-2*s)+2*s := by
  simp only [bridgeTime,panelTime,NNReal.coe_add,dyadic_real,NNReal.coe_sub
    (bridge_base_le hst),NNReal.coe_mul,NNReal.coe_ofNat]
  ring

theorem bridge_time_ge (hst : 4*s ≤ t) (n : ℕ) : t ≤ bridgeTime s t n := by
  have h := le_dyadic (t-2*s) n
  conv_lhs => rw [← bridge_time_zero hst]
  simp only [bridgeTime,panelTime,dyadic_zero]
  gcongr

theorem bridge_time_le (hst : 4*s ≤ t) (n : ℕ) : bridgeTime s t n ≤ dyadic t n := by
  rw [← NNReal.coe_le_coe,bridge_time_real hst,dyadic_real]
  linarith only [le_mul_of_one_le_left s.coe_nonneg
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n))]

theorem panel_time_ge (hst : 4*s ≤ t) (n : ℕ) : t ≤ 2*panelTime s t n := by
  have hh := bridge_time_ge hst (n+1)
  rwa [bridge_time_succ,← two_mul] at hh

theorem bridge_time_tendsto (hs : 0 < s) (hst : 4*s ≤ t) :
    Tendsto (bridgeTime s t) atTop atTop := by
  have hb : 0 < t-2*s := tsub_pos_of_lt
    ((mul_lt_mul_of_pos_right (by norm_num : (2 : ℝ≥0) < 4) hs).trans_le hst)
  apply tendsto_atTop_mono _ (dyadic_tendsto hb)
  intro n
  rw [bridgeTime,panelTime,add_assoc]
  exact le_add_of_nonneg_right (by positivity)

theorem bridge_base_pos (hs : 0 < s) (hst : 4*s ≤ t) : 0 < (t : ℝ)-2*s := by
  have hh : 4*(s : ℝ) ≤ t := by exact_mod_cast hst
  linarith [NNReal.coe_pos.mpr hs]

theorem bridge_angle (hs : 0 < s) (hst : 4*s ≤ t) (hρ : 0 < ρ)
    (hx : |(x : ℝ)| ≤ ρ*t/2) : |(x : ℝ)| / ((t : ℝ)-2*s) ≤ ρ := by
  have hh : 4*(s : ℝ) ≤ t := by exact_mod_cast hst
  rw [div_le_iff₀ (bridge_base_pos hs hst)]
  linarith only [hx,mul_le_mul_of_nonneg_left hh hρ.le]

theorem bridge_velocity (hs : 0 < s) (hst : 4*s ≤ t) (n : ℕ) :
    (bridgeSpace x n : ℝ) / (bridgeTime s t n : ℝ) ≤ |(x : ℝ)| / ((t : ℝ)-2*s) := by
  have hb := bridge_base_pos hs hst
  rw [bridge_space_real,bridge_time_real hst,div_le_div_iff₀ (by positivity) hb]
  linarith only [mul_nonneg (abs_nonneg (x : ℝ)) s.coe_nonneg]

theorem bridge_cone (hs : 0 < s) (hst : 4*s ≤ t) (hρ : 0 < ρ)
    (hx : |(x : ℝ)| ≤ ρ*t/2) (n : ℕ) :
    (bridgeSpace x n : ℝ) ≤ ρ*↑(bridgeTime s t n) := by
  have ht : 0 < t := (show 0 < 4*s by positivity).trans_le hst
  exact (div_le_iff₀ (NNReal.coe_pos.mpr (ht.trans_le (bridge_time_ge hst n)))).mp
    ((bridge_velocity hs hst n).trans (bridge_angle hs hst hρ hx))

theorem bridge_shape (hs : 0 < s) (hst : 4*s ≤ t) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4)
    (hx : |(x : ℝ)| ≤ ρ*t/2) {A : ℝ}
    (h : ∀ n, A ≤ B (bridgeTime s t n) (bridgeSpace x n) / 2^n) :
    A ≤ t * loss (|(x : ℝ)| / ((t : ℝ)-2*s)) := by
  have ht : 0 < t := (show 0 < 4*s by positivity).trans_le hst
  have ht' := NNReal.coe_pos.mpr ht
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,hn⟩ := ((bridge_time_tendsto hs hst).eventually
    (mean_shape_upper (show ρ < 1 by linarith) (div_pos hε ht'))).exists
  have hp := (bridgeTime s t n).coe_nonneg
  have h₀ : 0 ≤ (bridgeSpace x n : ℝ) := by exact_mod_cast bridge_space_nonneg x n
  have h₁ := hn (bridgeSpace x n) (by rw [abs_of_nonneg h₀]; exact bridge_cone hs hst hρ hx n)
  rw [shapeCost,Int.cast_zero,sub_zero] at h₁
  have h₂ := bridge_angle hs hst hρ hx
  have h₃ := bridge_velocity (x := x) hs hst n
  have h₄ := div_nonneg (abs_nonneg (x : ℝ)) (bridge_base_pos hs hst).le
  have h₅ := h₂.trans (show ρ ≤ 1 by linarith)
  have h₆ := loss_mono ⟨div_nonneg h₀ hp,h₃.trans h₅⟩ ⟨h₄,h₅⟩ h₃
  have h₈ := NNReal.coe_le_coe.mpr (bridge_time_le hst n)
  rw [dyadic_real] at h₈
  apply (h n).trans
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2^n)]
  apply h₁.trans
  have h₉ := mul_le_mul_of_nonneg_left h₈ (div_pos hε ht').le
  rw [mul_left_comm,div_mul_cancel₀ _ ht'.ne'] at h₉
  linarith only [mul_le_mul h₈ h₆ (loss_nonneg
    (by rw [abs_of_nonneg (div_nonneg h₀ hp)]; exact h₃.trans h₅)) (by positivity),h₉]

end
end KPZ.Fields
