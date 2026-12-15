module

public import KPZ.RoadUpper.Stretch

@[expose] public section

namespace KPZ.RoadUpper

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad Barrier
open scoped Witness

variable {α r s t p q : ℝ} {i j n h H R : ℕ} {x y z : ℤ} {ω : Sample n} {D : Box}

variable {σ v δ C : ℝ} {J : ℕ}

def ModelBound (α σ C δ : ℝ) :=
  ∃ (J : ℕ) (B : ℝ), 0 < J ∧ 1 ≤ B ∧ ∀ᶠ i : ℕ in atTop, ∀ n : ℕ,
    duration (i+J) ≤ 2*n → n ≤ duration (i+J) →
    ∃ R : ℕ, (R:ℝ) ≤ B*Dyad.radius α i ∧ R ≤ n^2 ∧
      ∀ q v : ℝ, δ*price α i ≤ q → q ≤ price α i → δ*angle α i ≤ v → v ≤ angle α i →
      loss v ≤ 2*q → ∀ x : ℤ, |(x:ℝ)| ≤ (1-σ)*(n*v) →
      x.natAbs ≤ R ∧ (∫ ω, stripCost (window 0 R) {0} {x} ω ∂grid 1 n) ≤ C*q*n

theorem model_bound (hl : 0 < loss (1/4)) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, Setup α → ∀ δ : ℝ, 0 < δ → ModelBound α σ C δ := by
  obtain ⟨d,hd⟩ := exists_int_gt (12/σ)
  have hd' : 0 < d := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 12/σ) hd.le)
  have hσd : 12 ≤ σ*d := by rw [mul_comm]; exact (div_lt_iff₀ hσ).mp hd |>.le
  let p := testMass (-expense d) 2 / 4
  have hp : 0 < p := div_pos (testMass_pos _ _) (by norm_num)
  obtain ⟨C,hC,h⟩ := strip_mean hl (lt_min hp zero_lt_one) (min_le_right _ _)
  have he := expense_pos hd'
  refine ⟨2*C*(expense d+4),by positivity,?_⟩
  intro α A δ hδ
  obtain ⟨M,hM,hm⟩ := chance A hσ hσ' hd' hσd
  obtain ⟨B,hB,hb⟩ := h α A
  obtain ⟨J,hJ,hj⟩ := stretch A hδ (show 1 ≤ M+B by linarith)
  obtain ⟨L,hL,hb⟩ := hb ((expense d+4)*2^J) (by positivity)
  obtain ⟨K,hK,hk⟩ := round_radius A hL hJ
  refine ⟨J,K,hJ,hK,?_⟩
  filter_upwards [hk,(tendsto_add_atTop_nat J).eventually hm,
    (tendsto_add_atTop_nat J).eventually hb,
    (radius_large A.alpha A.half).eventually_ge_atTop (8*((d:ℝ)+3)/(σ*δ))]
    with i hk hm hb hi n hn hn'
  obtain ⟨R,hR,hR',hr,hr'⟩ := hk n hn
  refine ⟨R,hr,hr',?_⟩
  intro q v hq hq' hv hv' hs x hx
  have hv₀ := (mul_pos hδ (angle_pos α i)).trans_le hv
  have hq₀ := (mul_pos hδ (price_pos α i)).trans_le hq
  have ha := amplitude_pos α (i+J)
  have hj₀ : 0 ≤ (J:ℝ) := by positivity
  obtain ⟨h₁,h₂,h₃⟩ := angle_bounds A hJ hn hn' hv hv' hδ
  have hxR : x.natAbs ≤ R := by
    have ht : |(x:ℝ)| ≤ R := hx.trans ((mul_le_of_le_one_left (by positivity)
      (by linarith : 1-σ ≤ 1)).trans (h₃.trans hR'))
    exact (Nat.cast_le (α := ℝ)).mp (by simpa using ht)
  refine ⟨hxR,?_⟩
  let b := 2^(i+J)*q
  obtain ⟨h₄,h₅⟩ := hj i q hq hq'
  have h₆ : 2*(M+J)*amplitude α (i+J) ≤ b :=
    (mul_le_mul_of_nonneg_right (show 2*(M+J) ≤ 2*(M+B+J) by linarith) ha.le).trans h₄
  have h₇ : 8*(d+3:ℝ) ≤ σ*(n*v) := by
    rw [div_le_iff₀ (by positivity),mul_comm _ (σ*δ),mul_assoc] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left h₁ hσ.le)
  have h₈ : n*loss v ≤ 2*b := by
    have hh : (n:ℝ) ≤ 2^(i+J) := by simpa using (Nat.cast_le (α := ℝ)).mpr hn'
    unfold b
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right hh hq₀.le]
  have ho := hm J n hn hn' b h₆ v hv₀ (hv'.trans (angle_one _ _)) h₇ h₂ h₈ x hx
  have h₉ : B*amplitude α (i+J) ≤ (expense d+4)*b := by
    apply le_trans _ (le_mul_of_one_le_left (by unfold b; positivity) (by linarith))
    exact (mul_le_mul_of_nonneg_right (by linarith : B ≤ 2*(M+B+J)) ha.le).trans h₄
  have h₁₀ : (expense d+4)*b ≤ (expense d+4)*2^J*amplitude α (i+J) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₅ (by positivity)
  apply (hb n R hn hn' hR hr' x hxR _ h₉ h₁₀ ((min_le_left _ _).trans ho)).trans
  have ht : (2:ℝ)^(i+J) ≤ 2*n := by simpa using (Nat.cast_le (α := ℝ)).mpr hn
  unfold b
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ C*(expense d+4)*q by positivity)]

end
end KPZ.RoadUpper
