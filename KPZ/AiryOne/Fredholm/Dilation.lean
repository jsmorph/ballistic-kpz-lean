module

public import KPZ.AiryOne.Fredholm.Defs
public import KPZDirectedLandscape.Fredholm.Thresholds.Measure
public import KPZDirectedLandscape.Fredholm.Core.Defs
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

namespace KPZ.AiryOne

open MeasureTheory Filter Set Topology KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

variable {m k : ℕ} {x y u v A B c M : ℝ} {ξ b : Fin m → ℝ}

abbrev Tag (m : ℕ) := Fin m × ℝ

abbrev MatrixKernel (m : ℕ) := Tag m → Tag m → ℝ

def series (b : Fin m → ℝ) (K : MatrixKernel m) :=
  ∑' k : ℕ, (-1 : ℝ)^k / (k.factorial : ℝ) *
    ∫ z, fredholmMinor K z ∂fredholmMinorMeasure b k

def resize (c : ℝ) (w : Tag m) : Tag m := (w.1,w.2/c)

def scaled (c : ℝ) (ξ : Fin m → ℝ) (w z : Tag m) :=
  1/c * kernel (fun i => ξ i/c^2) (resize c w) (resize c z)

theorem resize_preserving (hc : 0 < c) (b : Fin m → ℝ) :
    MeasurePreserving (resize c) (ENNReal.ofReal (1/c) • fredholmMeasure b)
      (fredholmMeasure fun i => b i/c) := by
  have hr : MeasurePreserving (fun x : ℝ => x/c) (ENNReal.ofReal (1/c) • volume) volume := by
    refine ⟨by fun_prop,?_⟩
    rw [Measure.map_smul _ (by fun_prop),show (fun x : ℝ => x/c) = (fun x => c⁻¹*x) by
      funext x;ring,Real.map_volume_mul_left (inv_ne_zero hc.ne'),inv_inv,abs_of_pos hc,
      ← mul_smul,← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ hc.ne',ENNReal.ofReal_one,
      one_smul]
  have h := (MeasurePreserving.id (Measure.count : Measure (Fin m))).prod hr
  rw [Measure.prod_smul_right] at h
  have he : resize c ⁻¹' Fredholm.thresholdSet (fun i => b i/c) = Fredholm.thresholdSet b := by
    ext w
    exact div_lt_div_iff_of_pos_right hc
  have hf : MeasurePreserving (resize c)
      (ENNReal.ofReal (1/c) • (Measure.count.prod volume)) (Measure.count.prod volume) := h
  have hg := hf.restrict_preimage (Fredholm.measurableSet_thresholdSet (fun i => b i/c))
  rw [he,Measure.restrict_smul] at hg
  exact hg

def resizeTuple (c : ℝ) (w : Fin k → Tag m) := fun i => resize c (w i)

theorem resizeTuple_preserving (hc : 0 < c) (b : Fin m → ℝ) (k : ℕ) :
    MeasurePreserving (resizeTuple c)
      (ENNReal.ofReal ((1/c)^k) • fredholmMinorMeasure b k)
      (fredholmMinorMeasure (fun i => b i/c) k) ∧
    MeasurableEmbedding (resizeTuple (m:=m) (k:=k) c) := by
  let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  let : SigmaFinite (fredholmMeasure (fun i => b i/c)) :=
    Fredholm.sigmaFinite_fredholmMeasure (fun i => b i/c)
  have hm : Measurable (resizeTuple (m:=m) (k:=k) c) :=
    Measurable.of_eval fun i => (resize_preserving hc b).measurable.comp (measurable_pi_apply i)
  refine ⟨⟨hm,?_⟩,hm.measurableEmbedding ?_⟩
  · refine (Measure.pi_eq (μ:=fun _ : Fin k => fredholmMeasure (fun i => b i/c)) ?_).symm
    intro s hs
    have hs' : MeasurableSet (Set.pi univ s) :=
      MeasurableSet.pi Set.countable_univ (fun i _ => hs i)
    have he : resizeTuple c ⁻¹' Set.pi univ s =
        Set.pi univ (fun i => resize c ⁻¹' s i) := by
      ext w
      simp [Set.mem_pi,resizeTuple]
    rw [Measure.map_apply hm hs',he,smul_apply,smul_eq_mul,fredholmMinorMeasure,
      Measure.pi_pi,ENNReal.ofReal_pow (by positivity)]
    have h (i : Fin k) : fredholmMeasure (fun i => b i/c) (s i) =
        ENNReal.ofReal (1/c) * fredholmMeasure b (resize c ⁻¹' s i) :=
      ((resize_preserving hc b).measure_preimage (hs i).nullMeasurableSet).symm
    simp only [h,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  intro w z h
  funext i
  have hh : resize c (w i) = resize c (z i) := congrFun h i
  have hf := congrArg Prod.fst hh
  have hs := congrArg Prod.snd hh
  exact Prod.ext hf ((div_left_inj₀ hc.ne').mp hs)

theorem scaled_minor (c : ℝ) (ξ : Fin m → ℝ) (w : Fin k → Tag m) :
    fredholmMinor (scaled c ξ) w = (1/c)^k *
      fredholmMinor (kernel (fun i => ξ i/c^2)) (resizeTuple c w) := by
  let A := Matrix.of (fun i j : Fin k =>
    kernel (fun i => ξ i/c^2) (resize c (w i)) (resize c (w j)))
  change ((1/c) • A).det = _ * A.det
  rw [Matrix.det_smul,Fintype.card_fin]

theorem dilation (hc : 0 < c) (ξ b : Fin m → ℝ) :
    series b (scaled c ξ) = cdf (fun i => ξ i/c^2) (fun i => b i/c) := by
  apply tsum_congr
  intro k
  congr 1
  obtain ⟨hm,he⟩ := resizeTuple_preserving hc b k
  rw [← hm.integral_comp he (fredholmMinor _),integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (scaled_minor c ξ))

theorem admissible_dilation (hc : 0 < c) (ξ b : Fin m → ℝ) :
    let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
    let : SigmaFinite (fredholmMeasure (fun i => b i/c)) :=
      Fredholm.sigmaFinite_fredholmMeasure (fun i => b i/c)
    Fredholm.IsAdmissible (fredholmMeasure b) (scaled c ξ) →
      Fredholm.IsAdmissible (fredholmMeasure (fun i => b i/c)) (kernel (fun i => ξ i/c^2)) := by
  intro _ _ h
  let K := kernel (fun i => ξ i/c^2)
  constructor
  · intro k
    obtain ⟨hm,he⟩ := resizeTuple_preserving hc b k
    apply (hm.integrable_comp_emb he).mp
    rw [integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top]
    have hs : Fredholm.minor (k:=k) K ∘ resizeTuple c =
        fun z => ((1/c)^k)⁻¹ * Fredholm.minor (scaled c ξ) z := by
      funext z
      change fredholmMinor K (resizeTuple c z) = _ * fredholmMinor _ z
      rw [scaled_minor,inv_mul_cancel_left₀ (by positivity)]
    rw [hs]
    exact (h.integrable_minor k).const_mul _
  refine h.summable_abs_integrals.congr (fun k => ?_)
  obtain ⟨hm,he⟩ := resizeTuple_preserving hc b k
  congr 1
  have hu := hm.integral_comp he (fun z => ‖Fredholm.minor K z‖)
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    ← integral_const_mul] at hu
  apply Eq.trans _ hu
  apply integral_congr_ae
  filter_upwards with z
  change ‖fredholmMinor (scaled c ξ) z‖ = _
  rw [scaled_minor,norm_mul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rfl

end
end KPZ.AiryOne
