module

public import KPZ.Flat.Gaussian
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

variable {σ : LineLaw} {D : ℝ≥0} {δ : ℝ} {P : Line → Prop}

def NearZero (δ : ℝ) (f : Line) := ∀ x : ℝ, |f x| ≤ δ*(1+|x|)

def envelope (δ : ℝ) (n : ℕ) := {f : Line | ∀ x : ℝ, |f x| ≤ n+δ/4*|x|}

theorem envelope_closed (δ : ℝ) (n : ℕ) : IsClosed (envelope δ n) := by
  rw [envelope,Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_le (continuous_eval_const x).abs continuous_const

theorem envelope_support (δ : ℝ) :
    ∀ᵐ f ∂(σ : Measure Line), ∀ n : ℕ, f ∈ envelope δ n →
      f ∈ ((σ : Measure Line).restrict (envelope δ n)).support :=
  ae_all_iff.mpr fun n => (ae_restrict_iff' (envelope_closed δ n).measurableSet).mp
    Measure.support_mem_ae

theorem near_of_envelope {f g : Line} {n : ℕ} (hd : 0 < δ)
    (hf : f ∈ envelope δ n) (hg : g ∈ envelope δ n)
    (h : ∀ x ∈ Icc (-(4*n/δ)) (4*n/δ), dist (f x) (g x) < δ) :
    NearZero δ (difference (f,g)) := by
  intro x
  have he : |f x - g x| ≤ δ*(1+|x|) := by
    rcases le_or_gt |x| (4*n/δ) with hx|hx
    · have ht := h x (abs_le.mp hx)
      rw [Real.dist_eq] at ht
      nlinarith [mul_nonneg hd.le (abs_nonneg x)]
    have ha := (div_lt_iff₀ hd).mp hx
    linarith [hf x,hg x,abs_sub (f x) (g x)]
  change |(√2)⁻¹ * (f x - g x)| ≤ _
  rw [abs_mul,abs_of_pos (by positivity : 0 < (√2)⁻¹)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀
    (Real.one_le_sqrt.mpr (by norm_num)))).trans he

theorem small_ball (h : Brownian.Law σ D) (hs : ∀ᵐ f ∂(σ : Measure Line), Sublinear f)
    (hp : ∀ᵐ f ∂(σ : Measure Line), P f) (hd : 0 < δ) :
    ∃ f : Line, P f ∧ NearZero δ f := by
  have hr := (difference_law h).quasiMeasurePreserving.ae hp
  rw [ProbabilityMeasure.toMeasure_prod] at hr
  obtain ⟨f,⟨hf,hu⟩,hp'⟩ := ((hs.and (envelope_support δ)).and
    (Measure.ae_ae_of_ae_prod hr)).exists
  obtain ⟨C,_,hc⟩ := hf (δ/4) (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_ge C
  have he : f ∈ envelope δ n := fun x => (hc x).trans (add_le_add_left hn _)
  let I := Icc (-(4*n/δ)) (4*n/δ)
  let U := {g : Line | ∀ x ∈ I, dist (f x) (g x) < δ}
  have ht : U ∈ 𝓝 f :=
    Metric.tendstoUniformlyOn_iff.mp
      (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
        (tendsto_id : Tendsto (fun g : Line => g) (𝓝 f) (𝓝 f)) I isCompact_Icc) δ hd
  have hz := (Measure.mem_support_iff_forall f).mp (hu n he) U ht
  rw [Measure.restrict_apply' (envelope_closed _ _).measurableSet] at hz
  obtain ⟨g,⟨h₁,h₂⟩,hg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hz.ne'
    (ae_restrict_of_ae hp')
  exact ⟨_,hg,near_of_envelope hd he h₂ h₁⟩

end
end KPZ.Flat
