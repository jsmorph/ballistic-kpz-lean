module

public import KPZ.Mixing.Views

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Comparison.Endpoint Response Equilibrium Calibration Real

variable {M D C A d p η δ e : ℝ} {s : ℝ≥0} {ρ : ProbabilityMeasure Profile}

theorem enlarged_box (hM : 1 ≤ M) (hD : D = M*d^(p+2))
    (hC : 1 ≤ C) (hp : 0 < p) (hd : 4*C ≤ d) (he : e ≤ 1) :
    C * (d^e)^p * (M*d) ≤ D/4 := by
  have hd' : 1 ≤ d := by linarith
  have hm := zero_lt_one.trans_le hM
  have hc := zero_lt_one.trans_le hC
  have hd₀ := zero_lt_one.trans_le hd'
  have hu : d^e ≤ d := by
    simpa using rpow_le_rpow_of_exponent_le hd' he
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),hD,rpow_add hd₀,rpow_two]
  calc
    _ = (4*C)*(d^e)^p*(M*d) := by ring
    _ ≤ d*d^p*(M*d) := by gcongr
    _ = _ := by ring

theorem error_rate {x : ℝ} (hx : 0 ≤ x) (h : x ≤ M) (hM : 1 ≤ M) (hd : 1 ≤ d)
    (hη : 0 < η) (he : e ≤ η) :
    (x/(M*d))^η ≤ (d^e)⁻¹ := by
  have hm := zero_lt_one.trans_le hM
  have hd' := zero_lt_one.trans_le hd
  have hu : x/(M*d) ≤ d⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (by positivity) hd',one_mul]
    gcongr
  apply (rpow_le_rpow (by positivity) hu hη.le).trans
  rw [inv_rpow hd'.le]
  exact inv_anti₀ (by positivity) (rpow_le_rpow_of_exponent_le hd he)

theorem width_parameter (hM : 1 ≤ M) (hD : M ≤ D) (hp : 0 < p) (e : ℝ) :
    ∃ d : ℝ, 1 ≤ d ∧ D = M*d^(p+2) ∧ (d^e)⁻¹ = (M/D)^(2*(e/(2*(p+2)))) := by
  have hm := zero_lt_one.trans_le hM
  have hd := hm.trans_le hD
  have hp' : 0 < p+2 := by positivity
  let d := (D/M)^(p+2)⁻¹
  refine ⟨d,one_le_rpow ((one_le_div hm).mpr hD) (by positivity),?_,?_⟩
  · rw [show d^(p+2) = D/M from rpow_inv_rpow (by positivity) hp'.ne',
      mul_div_cancel₀ _ hm.ne']
  unfold d
  rw [← rpow_mul (by positivity),← inv_rpow (by positivity),inv_div]
  congr 1
  field_simp

theorem inverse_exp_le {v : ℝ} (hv : 0 < v) : exp (-v) ≤ v⁻¹ := by
  rw [exp_neg]
  exact inv_anti₀ hv (by linarith only [add_one_le_exp v])


theorem mixing (hρ : StationarySlopes ρ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {ι : Type} [Fintype ι], ∀ M D : ℝ, 1 ≤ M → M ≤ D →
      ∀ (m : ι → ℕ), (∀ i, 0 < m i ∧ (m i:ℝ) ≤ M) →
      ∀ (a : ι → ℤ), Pairwise (fun i j => D ≤ |(a i:ℝ) - a j|) →
      ∀ F : ∀ i, Test (m i),
        bias (ρ : Measure Profile) (fun i => (F i).equilibrium ρ (a i)) ≤
          C * Fintype.card ι * (M/D)^(2*η) := by
  obtain ⟨A,η,hA,hη,hg⟩ := gradient hρ
  obtain ⟨C,p,δ,hC,hp,hδ,hf⟩ := flat
  obtain ⟨T,hT⟩ := eventually_atTop.mp hf
  let e := min η (min δ 1)
  let L := max (4*C) (T:ℝ)
  let K := max L (A+2*C)
  have hL : 4*C ≤ L := le_max_left _ _
  have hK : L ≤ K := le_max_left _ _
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have heδ : e ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have heη : e ≤ η := min_le_left _ _
  have hk : 0 < K := by linarith
  have hc := zero_lt_one.trans_le hC
  refine ⟨2*K,e/(2*(p+2)),by positivity,by positivity,?_⟩
  intro ι _ M D hM hD m hm a ha F
  obtain ⟨d,hd,h₁,h₂⟩ := width_parameter hM hD hp e
  rw [← h₂]
  have hd' := zero_lt_one.trans_le hd
  have hu := rpow_pos_of_pos hd' e
  rcases lt_or_ge d L with hdL|hdL
  · rcases isEmpty_or_nonempty ι with hι|hι
    · simp [bias]
    have hi : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    apply (bias_le_two (fun i => (F i).stationary ρ (a i))).trans
    rw [← div_eq_mul_inv,le_div_iff₀ hu]
    have hdK : d^e ≤ K :=
      (show d^e ≤ d by simpa using rpow_le_rpow_of_exponent_le hd he').trans
        (hdL.le.trans hK)
    exact (mul_le_mul_of_nonneg_left hdK (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_mul_of_one_le_right (by positivity) hi)
  obtain ⟨s,hs,hw⟩ := time_of_width (show 1 ≤ M*d from one_le_mul_of_one_le_of_one_le hM hd)
  have hds : d ≤ (s:ℝ) := by
    have hh : M*d ≤ (s:ℝ) := hw ▸ spatialWidth_le s
    exact (le_mul_of_one_le_left hd'.le hM).trans hh
  have hts : T ≤ s := NNReal.coe_le_coe.mp ((le_max_right _ _).trans (hdL.trans hds))
  have hmd : M ≤ spatialWidth s := by rw [hw]; exact le_mul_of_one_le_right (by linarith) hd
  have hm' (i) := (hm i).2.trans hmd
  have hdδ := (rpow_le_rpow_of_exponent_le hd heδ).trans (rpow_le_rpow hd'.le hds hδ.le)
  have hbox := hT s hts _ (one_le_rpow hd he.le) hdδ
  have hR : C*(d^e)^p*spatialWidth s ≤ D/4 := by
    rw [hw]
    exact enlarged_box hM h₁ hC hp (hL.trans hdL) he'
  have hl (i) : error (coupling ρ s)
      ((F i).equilibrium ρ (a i) ∘ current) ((F i).flat ρ (a i) ∘ Prod.snd) ≤ A*(d^e)⁻¹ := by
    apply (hg s hs _ (hm i).1 (hm' i) (a i) (F i)).trans
    rw [hw]
    exact mul_le_mul_of_nonneg_left
      (error_rate (Nat.cast_nonneg _) (hm i).2 hM hd hη heη) hA.le
  apply (compare_views hρ (by linarith : 0 < D) ha hm' F hl hbox hR).trans
  calc
    _ ≤ 2 * Fintype.card ι * (A*(d^e)⁻¹ + 2*(C*(d^e)⁻¹)) := by
      gcongr
      exact inverse_exp_le hu
    _ = 2 * (A+2*C) * Fintype.card ι * (d^e)⁻¹ := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end
end KPZ.Mixing
