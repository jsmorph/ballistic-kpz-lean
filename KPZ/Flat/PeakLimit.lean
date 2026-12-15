module

public import KPZ.Flat.Tents

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

variable {σ : LineLaw} {P Q : FieldLaw} {τ : Time} {F : Passage}
variable {ι : Type} [Fintype ι] {z d : ι → ℝ}

namespace Tents

theorem close {g : ℝ → ℝ} (hg : Continuous g) (z d : ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i, 0 ≤ (n:ℝ)+d i ∧
      ∀ x : ℝ, |x-z i| < scale n →
        |g x - g (z i)| < ε ∧ scale n*(1+|x|) < ε := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := z i)) ε hε
  have ht := scale_limit.mul_const (2+|z i|)
  rw [zero_mul] at ht
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-d i)),
    scale_limit.eventually_lt_const hδ,scale_limit.eventually_lt_const zero_lt_one,
    ht.eventually_lt_const hε] with n hn hd hs ht
  refine ⟨by linarith,fun x hx => ?_⟩
  have h₁ := h (x := x) (by rw [Real.dist_eq]; exact hx.trans hd)
  rw [Real.dist_eq] at h₁
  refine ⟨h₁,lt_of_le_of_lt ?_ ht⟩
  apply mul_le_mul_of_nonneg_left _ (scale_pos n).le
  linarith [abs_sub_abs_le_abs_sub x (z i)]

variable [Nonempty ι]

def optimum (z d : ι → ℝ) (g : ℝ → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => d i + g (z i))

theorem comparison {g : ℝ → ℝ} {c A : ℝ} (hc : 0 < c)
    (hA : ∀ x : ℝ, g x + c*|x| ≤ A) (hg : Continuous g)
    (hz : Function.Injective z) (d : ι → ℝ) {f : ℕ → Line} (hf : ∀ n, NearZero (scale n) (f n))
    {t : ℕ → ℝ} (ht : ∀ n, IsGreatest (range (fun x => f n x + peaks z d n x + g x - n))
      (t n)) : Tendsto t atTop (𝓝 (optimum z d g)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [separated hz,close hg z d (by positivity : 0 < ε/3),
    scale_limit.eventually_lt_const hc,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (A+c-optimum z d g))]
      with n hs hu hc' hn
  have h (i : ι) (x : ℝ) (hx : |x-z i| < scale n) :
      |g x - g (z i)| < ε/3 ∧ |f n x| < ε/3 := by
    obtain ⟨hg,hf'⟩ := (hu i).2 x hx
    exact ⟨hg,(hf n x).trans_lt hf'⟩
  rw [Real.dist_eq,abs_lt]
  constructor
  · obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => d i + g (z i))
    have hx : |z i-z i| < scale n := by simpa using scale_pos n
    have hl := (ht n).2 (mem_range_self (z i))
    rw [local_value hs hx,value_self (scale_pos n)] at hl
    unfold optimum
    rw [hi]
    linarith only [hl,(abs_lt.mp (h i _ hx).2).1,hε]
  obtain ⟨x,hx⟩ := (ht n).1
  dsimp only at hx
  rw [← hx]
  by_cases he : ∃ i, |x-z i| < scale n
  · obtain ⟨i,hi⟩ := he
    rw [local_value hs hi]
    have hv := value_le (scale_pos n) (hu i).1 (z i) x
    have hm : d i + g (z i) ≤ optimum z d g :=
      Finset.le_sup' (fun i => d i + g (z i)) (Finset.mem_univ i)
    obtain ⟨h₁,h₂⟩ := h i x hi
    linarith only [hv,hm,(abs_lt.mp h₁).2,(abs_lt.mp h₂).2,hε]
  push Not at he
  rw [outside he]
  have he' := (le_abs_self _).trans ((hf n x).trans
    (mul_le_mul_of_nonneg_right hc'.le (by positivity)))
  linarith only [he',hA x,hn,hε]


def maximum (τ : Time) (z d : ι → ℝ) (F : Passage) :=
  optimum z d (offer τ (0,F) 0)

theorem measurable_maximum (τ : Time) (z d : ι → ℝ) : Measurable (maximum τ z d) := by
  have h := Finset.measurable_sup' Finset.univ_nonempty
    (f := fun i (F : Passage) => d i + offer τ (0,F) 0 (z i))
    (fun _ _ => by fun_prop)
  convert h using 1
  funext F
  simp only [maximum,optimum,Finset.sup'_apply]

theorem limit (h : Normalized σ P) (hz : Function.Injective z) {f : ℕ → Line}
    (hn : ∀ n, NearZero (scale n) (f n))
    (hs : ∀ n, Sublinear (f n + perturbation z d n)) (τ : Time) :
    TendstoInDistribution (fun n F => output τ (f n + perturbation z d n) F - offset z d n)
      atTop (maximum τ z d) (fun _ => (P : Measure Passage)) P := by
  have hm (n : ℕ) := (measurable_output τ (f n + perturbation z d n)).sub_const (offset z d n)
  refine (tendstoInMeasure_of_tendsto_ae
    (fun n => (hm n).aestronglyMeasurable) ?_).tendstoInDistribution
      (fun n => (hm n).aemeasurable)
  obtain ⟨η,hη,hF⟩ := h.coercivity
  filter_upwards [h.field.reversal.quasiMeasurePreserving.ae hF] with F hK
  obtain ⟨c,A,hc,hA⟩ := linear_loss hK hη τ
  apply comparison hc hA (by fun_prop) hz d hn
  intro n
  have he (x : ℝ) : f n x + peaks z d n x + offer τ (0,F) 0 x - n =
      offer τ (f n + perturbation z d n,F) 0 x - offset z d n := by
    rw [offer_shift τ (f n + perturbation z d n),ContinuousMap.add_apply]
    linarith only [centered z d n x]
  obtain ⟨⟨y,hy⟩,hu⟩ := maximizing hK hη (hs n) τ
  constructor
  · exact ⟨y,(he y).trans (congrArg (· - offset z d n) hy)⟩
  rintro _ ⟨x,rfl⟩
  exact (he x).trans_le (sub_le_sub_right (hu (mem_range_self x)) _)

end Tents

end
end KPZ.Flat
