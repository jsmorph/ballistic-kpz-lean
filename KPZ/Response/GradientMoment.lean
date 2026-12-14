module

public import KPZ.Response.CurrentUniqueness
public import KPZ.Response.GradientVariation

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Equilibrium Calibration
open scoped ENNReal

theorem walkLaw_zero : walkLaw 0 = Measure.dirac 0 := by
  have h := (scale_walk_law (a := 0) (V := 0) (U := 0) (by simp)).map_eq
  simpa [Measure.map_const] using h.symm

theorem flatten_law {P : Measure Heights} [IsProbabilityMeasure P] (t : ℝ≥0) :
    MeasurePreserving (fun p : Heights × Slice => ((0 : Heights),p.2))
      (P.prod (clocks t)) (sampleLaw 0 t) := by
  have h : MeasurePreserving (fun _ : Heights => (0 : Heights)) P (walkLaw 0) :=
    ⟨measurable_const,by simp [walkLaw_zero,Measure.map_const]⟩
  exact h.prod (MeasurePreserving.id (clocks t))

theorem NormBound.finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} {p : ℝ≥0∞} {A : ℝ} (hp : 1 ≤ p)
    (h : ∀ i, NormBound μ (X i) p A) (s : Finset ι) :
    NormBound μ (fun x => ∑ i ∈ s, X i x) p (s.card*A) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact ⟨MemLp.zero,by change lpNorm (0 : Ω → ℝ) p μ ≤ 0; rw [lpNorm_zero]⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha,Finset.card_insert_of_notMem ha,Nat.cast_add_one,
      add_mul,one_mul,add_comm _ A]
    exact (h a).add ih hp

theorem evolved_translate (i : ℤ) (x : Heights) {ω : Slice}
    (hω : Regular (relabel (Equiv.addRight i) ω)) (j : ℤ) :
    evolved (translate i x) (relabel (Equiv.addRight i) ω) j =
      evolved x ω (j+i) - walk i x := by
  have he : initial (translate i x) = fun k => translate i (initial x) k + (-walk i x) := by
    funext k
    simp only [initial,walk_translate,translate,sub_eq_add_neg]
  simp only [evolved,he,evolution_add _ hω,evolution_translate,sub_eq_add_neg]

theorem gradientGap_translate (P : Measure Heights) (t : ℝ≥0) (i : ℤ) :
    gradientGap 0 ∘ shiftSample i =ᵐ[P.prod (clocks t)] gradientGap i := by
  have h := (relabel_clocks (Equiv.addRight i) t).quasiMeasurePreserving.ae (regular_ae t)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with p hp
  have h₀ (j) : evolved 0 (relabel (Equiv.addRight i) p.2) j = evolved 0 p.2 (j+i) := by
    have he := evolved_translate i 0 hp j
    rw [show translate i 0 = 0 from rfl] at he
    simpa [walk] using he
  simp only [Function.comp_apply,shiftSample,Prod.map,gradientGap,evolved_translate _ _ hp,
    h₀,zero_add,add_comm 1 i]
  ring

variable {P : Measure Heights} [IsProbabilityMeasure P]

private theorem Diffusive.gap_two (hd : Diffusive P)
    (hl : Localized P) (hf : Localized (walkLaw 0))
    (ht : ∀ i, MeasurePreserving (translate i) P P) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ i : ℤ,
      NormBound (P.prod (clocks n)) (gradientGap i) 2 (C*beta n) := by
  obtain ⟨A,hA,ha⟩ := hl.gain_bound (p := 2) (by norm_num) (by norm_num)
  obtain ⟨B,hB,hb⟩ := hf.gain_bound (p := 2) (by norm_num) (by norm_num)
  obtain ⟨C,hC,hc⟩ := hd 2 (by norm_num)
  refine ⟨2*A+2*B+C,by positivity,?_⟩
  filter_upwards [ha,hb] with n ha hb
  have hg (i) : NormBound (P.prod (clocks n)) (gain walk n i) 2 (A*beta n) :=
    (ha.comp ((ht i).prod (relabel_clocks (Equiv.addRight i) n))).congr
      (gain_translate_ae P n i)
  have hflat (i) := (gain_norm_at hb i).comp (flatten_law (P := P) n)
  have hw : NormBound P (walk 1) 2 C := by simpa using hc 1
  have hi := hw.comp (measurePreserving_fst (ν := clocks n))
  have hh := ((((hg 1).add hi (by norm_num)).sub (hg 0) (by norm_num)).sub
    ((hflat 1).sub (hflat 0) (by norm_num)) (by norm_num))
  have h₀ : NormBound (P.prod (clocks n)) (gradientGap 0) 2 ((2*A+2*B+C)*beta n) := by
    apply (hh.mono (by linarith [mul_le_mul_of_nonneg_left (beta_one_le (n:ℝ≥0)) hC.le])).congr
    filter_upwards with p
    have he (j) : walk j 0 = 0 := by simp [walk]
    simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply,gain,output,gradientGap,evolved,
      show ∀ x, initial x = fun j => walk j x from fun _ => rfl,zero_add,walk_zero,he]
    ring
  intro i
  exact (h₀.comp ((ht i).prod (relabel_clocks (Equiv.addRight i) n))).congr
    (gradientGap_translate P n i)

theorem gradientGap_mean (ht : ∀ i, MeasurePreserving (translate i) P P)
    (t : ℝ≥0) (i : ℤ) :
    (∫ p, |gradientGap i p| ∂P.prod (clocks t)) =
      ∫ p, |gradientGap 0 p| ∂P.prod (clocks t) := by
  have h : MeasurePreserving (shiftSample i) (P.prod (clocks t)) (P.prod (clocks t)) :=
    (ht i).prod (relabel_clocks _ _)
  rw [← integral_preserving h (f := fun p => |gradientGap 0 p|) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [gradientGap_translate P t i] with p hp
  exact congrArg abs hp.symm

theorem Diffusive.variation_two (hd : Diffusive P)
    (hl : Localized P) (hf : Localized (walkLaw 0))
    (ht : ∀ i, MeasurePreserving (translate i) P P) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (∀ i : ℤ, Integrable (gradientGap i) (P.prod (clocks n))) ∧
      ∀ ℓ : ℕ, (ℓ:ℝ) ≤ spatialWidth n →
        NormBound (P.prod (clocks n)) (gradientTotal ℓ) 2 (n*C*beta n) ∧
        (∫ p, gradientTotal ℓ p ∂P.prod (clocks n)) =
          ℓ * ∫ p, |gradientGap 0 p| ∂P.prod (clocks n) := by
  obtain ⟨C,hC,h⟩ := hd.gap_two hl hf ht
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn
  have hi (i : ℤ) := (hn i).finite.integrable (by norm_num)
  refine ⟨hi,?_⟩
  intro ℓ hℓ
  constructor
  · have hs := NormBound.finset_sum (by norm_num : (1:ℝ≥0∞) ≤ 2)
      (fun i : ℕ => (hn i).abs) (Finset.range ℓ)
    have hb := beta_pos (n:ℝ≥0)
    have h' : (ℓ:ℝ) ≤ n := hℓ.trans (by simpa using spatialWidth_le n)
    apply hs.mono
    rw [Finset.card_range,← mul_assoc]
    gcongr
  · simp_rw [gradientTotal_eq]
    rw [integral_finsetSum (Finset.range ℓ) (fun i _ => (hi i).abs)]
    simp only [gradientGap_mean ht,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end Response

end
end KPZ
