module

public import KPZ.Reference.Mixture
public import KPZ.Brownian.Partition

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Profiles
open Response (walk)

def clock (a : Rate) (c : ℝ) (x : Row) : Row :=
  fun i => duration a (walk i x)/c^2

def sample (a : Rate) (c : ℝ) (w : Row × Line) : Row :=
  fun i => Brownian.increments c (clock a c w.1) w.2 i + shift a (w.1 i)

def mixedRow (a : Rate) (w : Rows) : Row :=
  fun i => mixture a (w.1 i,w.2 i)

@[fun_prop] theorem measurable_clock (a : Rate) (c : ℝ) :
    Measurable (clock a c) := by unfold clock duration; fun_prop

@[fun_prop] theorem measurable_sample (a : Rate) (c : ℝ) : Measurable (sample a c) := by
  unfold sample Brownian.increments shift duration
  fun_prop

@[fun_prop] theorem measurable_mixedRow (a : Rate) : Measurable (mixedRow a) := by
  unfold mixedRow
  fun_prop

theorem mixedRow_law (a : Rate) :
    MeasurePreserving (mixedRow a)
      ((iid (expMeasure 1)).prod (iid (gaussianReal 0 1))) (iid (stepLaw a)) := by
  have hm : MeasurePreserving (fun x : ℤ → ℝ × ℝ => fun i => mixture a (x i))
      (iid ((expMeasure 1).prod (gaussianReal 0 1))) (iid (stepLaw a)) := by
    refine ⟨Measurable.of_eval fun i => (measurable_mixture a).comp (measurable_pi_apply i),?_⟩
    have he := Measure.infinitePi_map_pi (fun _ : ℤ => (expMeasure 1).prod (gaussianReal 0 1))
      (f := fun _ => mixture a) (fun _ => measurable_mixture a)
    simp only [(mixture_law a).map_eq] at he
    exact he
  exact hm.comp (pairing (expMeasure 1) (gaussianReal 0 1))

theorem walk_one (x : Row) (i : ℤ) : walk i x - walk (i-1) x = x i := by
  have hi := congrFun (gradient_profile x 0) i
  simpa [gradient,profile] using hi

theorem clock_increment (a : Rate) (c : ℝ) (x : Row) (i : ℤ) :
    clock a c x i - clock a c x (i-1) = duration a (x i)/c^2 := by
  unfold clock duration
  rw [← sub_div,← sub_div,walk_one]

theorem clock_mono (a : Rate) (c : ℝ) {x : Row} (hx : ∀ i, 0 ≤ x i) :
    Monotone (clock a c x) := by
  intro i j hij
  have hh : walk i x ≤ walk j x := sub_nonneg.mp (by
    rw [Response.walk_sub hij]
    exact Finset.sum_nonneg fun i _ => hx i)
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hh (mul_nonneg a.property.1.le (sub_nonneg.mpr a.property.2.le)))
      (sq_nonneg c)

theorem clock_nonneg : ∀ᵐ x ∂iid (expMeasure 1), ∀ i, 0 ≤ x i :=
  ae_all_iff.mpr fun i => (measurePreserving_eval_infinitePi
    (fun _ : ℤ => expMeasure 1) i).quasiMeasurePreserving.ae ae_nonneg

variable {σ : LineLaw} {c : ℝ}

theorem conditional_sample (h : Brownian.Law σ 2) (a : Rate) (hc : 0 < c)
    {x : Row} (hx : ∀ i, 0 ≤ x i) :
    (σ : Measure Line).map (fun f => sample a c (x,f)) =
      (iid (gaussianReal 0 1)).map (fun z => mixedRow a (x,z)) := by
  let b := fun i => √(2*duration a (x i))
  let v (i : ℤ) : ℝ≥0 := ⟨b i ^ 2,sq_nonneg _⟩
  have hv (i : ℤ) : (v i:ℝ) = c^2*((2:ℝ≥0):ℝ)*(clock a c x i - clock a c x (i-1)) := by
    rw [clock_increment]
    change b i ^ 2 = _
    rw [show b i ^ 2 = 2*duration a (x i) from
      Real.sq_sqrt (mul_nonneg (by norm_num) (duration_nonneg a (hx i)))]
    push_cast
    field_simp
  have he := (h.increments_law c _ (clock_mono a c hx) v hv).map_eq
  have hn : (iid (gaussianReal 0 1)).map (fun z => fun i => b i * z i) =
      Measure.infinitePi fun i => gaussianReal 0 (v i) := by
    have hm := Measure.infinitePi_map_pi (fun _ : ℤ => gaussianReal 0 1)
      (f := fun i => fun y => b i * y) (by fun_prop)
    simp only [gaussianReal_map_const_mul,mul_zero,mul_one] at hm
    exact hm
  let add (y : Row) : Row := fun i => y i + shift a (x i)
  have ha : Measurable add := by unfold add; fun_prop
  have hh := congrArg (Measure.map add) (he.trans hn.symm)
  rw [Measure.map_map ha (Brownian.measurable_increments _ _),
    Measure.map_map ha (by fun_prop)] at hh
  exact hh

theorem sample_law (h : Brownian.Law σ 2) (a : Rate) (hc : 0 < c) :
    MeasurePreserving (sample a c)
      ((iid (expMeasure 1)).prod (σ : Measure Line)) (iid (stepLaw a)) := by
  refine ⟨measurable_sample a c,?_⟩
  rw [← (mixedRow_law a).map_eq]
  ext S hS
  rw [Measure.map_apply (measurable_sample a c) hS,
    Measure.map_apply (measurable_mixedRow a) hS,
    Measure.prod_apply ((measurable_sample a c) hS),
    Measure.prod_apply ((measurable_mixedRow a) hS)]
  apply lintegral_congr_ae
  filter_upwards [clock_nonneg] with x hx
  have he := congrArg (fun μ : Measure Row => μ S) (conditional_sample h a hc hx)
  change ((σ : Measure Line).map (fun f => sample a c (x,f))) S =
    ((iid (gaussianReal 0 1)).map (fun z => mixedRow a (x,z))) S at he
  rw [Measure.map_apply (by fun_prop : Measurable (fun f => sample a c (x,f))) hS,
    Measure.map_apply (by fun_prop : Measurable (fun z => mixedRow a (x,z))) hS] at he
  exact he

theorem sample_walk (a : Rate) (hc : 0 < c) (w : Row × Line) (i : ℤ) :
    walk i (sample a c w) / c = w.2 (clock a c w.1 i) - w.2 0 +
      c*(2*a.val-1)*clock a c w.1 i := by
  let F : Row := fun j => c*w.2 (clock a c w.1 j) + c^2*(2*a.val-1)*clock a c w.1 j
  have hg : sample a c w = gradient F := by
    funext j
    simp only [sample,Brownian.increments,gradient,F,shift]
    have he := clock_increment a c w.1 j
    rw [eq_add_of_sub_eq he]
    field_simp
    ring
  have hp := congrFun (profile_gradient F) i
  have hz : clock a c w.1 0 = 0 := by simp [clock,duration]
  rw [hg]
  change walk i (gradient F) + F 0 = F i at hp
  rw [eq_sub_of_add_eq hp]
  simp only [F,hz]
  field_simp
  ring

end
end KPZ.Reference
