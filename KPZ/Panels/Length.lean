module

public import KPZ.Panels.LengthDet
public import KPZ.Panels.Compression

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction KPZ.Lattice Hull

variable {J P : ℕ} {U : Ultrafilter ℕ} {C : ℕ → Setup} {κ K : ℝ}

theorem regulation (hs : Spacing J P) (hκ : 0 < κ)
    (hK : Supports (U:Filter ℕ) C P κ K) (B : ℕ → ℕ) (L : ℝ) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ n in (U:Filter ℕ),
      OnEvents (inputs (C n).Λ) (fun N ω => ∀ X,
        Eligible (C n) (B n) L N ω X →
          variation (C n) X N ≤ D*N ∧ DebitBound (C n) P ω X N (D*N)) := by
  let δ := κ/(2*(extraRate J+1))
  have he := extraRate_nonneg J
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : extraRate J*δ ≤ κ/2 := by
    have h₁ : δ*(2*(extraRate J+1)) = κ := div_mul_cancel₀ _ (by positivity)
    linarith only [h₁,hd]
  obtain ⟨G,hG,hg⟩ := ordinary_bound hs hd
  obtain ⟨f,hf,h⟩ := hg hK hκ.le
  let A := baseRate J κ L + extraRate J*(G+2*f)
  obtain ⟨M,hM⟩ := exists_nat_gt (2*A/κ)
  have hM' : 2*A ≤ M*κ := ((div_lt_iff₀ hκ).mp hM).le
  obtain ⟨D,hD⟩ := exists_nat_gt (max (M:ℝ) (G+2*f+δ*M))
  have h₁ := lt_of_le_of_lt (le_max_left _ _) hD
  have h₂ := lt_of_le_of_lt (le_max_right _ _) hD
  have h₃ : M < D := by exact_mod_cast h₁
  refine ⟨D,by omega,?_⟩
  filter_upwards [h] with n hn
  apply hn.eventual_mono
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (B n),
    length_det (C n) hs hκ.le L] with N hN hb hdet
  rintro ω hω X ⟨hx,hx₀,hL⟩
  let V := variation (C n) X N
  let Z := (G+2*f)*N+δ*V
  have hz : Budget (C n) P ω X N κ 0 Z := by
    apply (hω X hx (hx₀.trans hb)).pay_fee hf
    unfold Z V
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith only [mul_le_mul_of_nonneg_left hN' hf]
  have hv : (V:ℝ) ≤ M*N := by
    apply le_of_mul_le_mul_left _ hκ
    have h₄ : κ*V ≤ baseRate J κ L*N + extraRate J*Z := hdet ω X Z hx hL hz
    unfold Z at h₄
    unfold A at hM'
    linarith only [h₄,mul_le_mul_of_nonneg_right hM' (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) V)]
  have hw : V ≤ M*N := by exact_mod_cast hv
  refine ⟨hw.trans (Nat.mul_le_mul_right _ h₃.le),Budget.negative (hz.mono ?_) hκ.le⟩
  unfold Z
  linarith only [mul_le_mul_of_nonneg_left hv hd.le,
    mul_le_mul_of_nonneg_right h₂.le (Nat.cast_nonneg (α := ℝ) N)]

theorem negative (hs : Spacing J P) (hκ : 0 < κ) (hK : Supports (U:Filter ℕ) C P κ K)
    (B : ℕ → ℕ) (L : ℝ) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ n in (U:Filter ℕ), ∀ η > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      (inputs (C n).Λ).real {ω | ¬ ∀ X, Eligible (C n) (B n) L N ω X →
        DebitBound (C n) P ω X N (D*N)} ≤ η := by
  obtain ⟨D,hD,h⟩ := regulation hs hκ hK B L
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with n hn
  intro η hη
  exact (hn.mono fun N ω hw X hX => (hw X hX).2).measure hη

theorem length_bound (hs : Spacing J P) (hκ : 0 < κ) (hK : Supports (U:Filter ℕ) C P κ K)
    (B : ℕ → ℕ) (L : ℝ) (d : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ n in (U:Filter ℕ), ∀ η > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      (inputs (C n).Λ).real {ω | ¬ ∀ X, Eligible (C n) (B n) L N ω X →
        Tour 0 (D*N) (cells (C n) X N d) ∧
        ∀ T, movement (C n) X N T ≤ D*N} ≤ η := by
  obtain ⟨D,hD,h⟩ := regulation hs hκ hK B L
  refine ⟨tourFactor d*D,Nat.mul_pos (tourFactor_pos d) hD,?_⟩
  filter_upwards [h] with n hn
  intro η hη
  apply OnEvents.measure _ hη
  apply hn.eventual_mono
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (B n)] with N hN hb
  intro ω hw X hX
  have hx := (hw X hX).1
  constructor
  · apply (path_tour (hX.2.1.trans hb) hN d).mono
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hx
  · intro T
    apply (movement_bound _ _ _ _).trans
    exact_mod_cast hx.trans (Nat.mul_le_mul_right N (tourFactor_large (le_refl D) d))

end
end KPZ.Panels
