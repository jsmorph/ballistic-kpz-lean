module

public import KPZ.Response.Coding
public import KPZ.Response.SquareTest

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Equilibrium ProbabilityTheory

def outputIncrement (a : ℤ) (ℓ : ℕ) (p : Heights × Slice) :=
  evolved p.1 p.2 (a+ℓ) - evolved p.1 p.2 a

def localFlat (n R : ℕ) (i : ℤ) (ω : Slice) :=
  localGain n R (-floorSize n R) i (0,ω)

def localIncrement (n R : ℕ) (a : ℤ) (ℓ : ℕ) (ω : Slice) :=
  localFlat n R (a+ℓ) ω - localFlat n R a ω

@[fun_prop] theorem measurable_outputIncrement (a : ℤ) (ℓ : ℕ) :
    Measurable (outputIncrement a ℓ) :=
  (measurable_evolved _).sub (measurable_evolved _)

@[fun_prop] theorem measurable_localFlat (n R : ℕ) (i : ℤ) : Measurable (localFlat n R i) :=
  (measurable_localGain _ _ _ _).comp (show
    Measurable (fun ω : Slice => ((0 : Heights),ω)) by fun_prop)

@[fun_prop] theorem measurable_localIncrement (n R : ℕ) (a : ℤ) (ℓ : ℕ) :
    Measurable (localIncrement n R a ℓ) :=
  (measurable_localFlat _ _ _).sub (measurable_localFlat _ _ _)

theorem stationary_increment {ρ : ProbabilityMeasure Profile} (t : ℝ≥0) (a : ℤ) (ℓ : ℕ) :
    increment a (a+ℓ) ∘ realSlopes ∘ (fun p : Profile × Slice => advance p.1 p.2) =ᵐ[
      (ρ : Measure Profile).prod (clocks t)]
      outputIncrement a ℓ ∘ Prod.map realSlopes id := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_ae t)] with p hp
  have he (i) := stationary_anchor hp t i p.1
  simp only [Function.comp_apply,increment,Pi.sub_apply,walk_realSlopes,← he,anchor,output,
    outputIncrement,evolved,Prod.map,id_eq]
  have hw : initial (realSlopes p.1) = fun i => pinned i p.1 := funext (walk_realSlopes _)
  rw [hw]
  ring

theorem stationary_covariance {ρ : ProbabilityMeasure Profile} (hρ : StationarySlopes ρ)
    (t : ℝ≥0) (a b : ℤ) (ℓ : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    covariance (f ∘ increment a (a+ℓ)) (f ∘ increment b (b+ℓ)) (stationaryLaw ρ) =
      covariance (f ∘ outputIncrement a ℓ) (f ∘ outputIncrement b ℓ)
        ((stationaryLaw ρ).prod (clocks t)) := by
  have h := (realSlopes_law ρ).comp (hρ.stationary t)
  have h' := (realSlopes_law ρ).prod (MeasurePreserving.id (clocks t))
  have hi (i) : AEStronglyMeasurable (f ∘ increment i (i+ℓ)) (stationaryLaw ρ) :=
    (hf.comp ((measurable_walk (i+ℓ)).sub (measurable_walk i))).aestronglyMeasurable
  have hj (i) := (hf.comp (measurable_outputIncrement i ℓ)).aestronglyMeasurable
    (μ := (stationaryLaw ρ).prod (clocks t))
  rw [← covariance_comp h (hi a) (hi b),← covariance_comp h' (hj a) (hj b)]
  apply covariance_congr
  · filter_upwards [stationary_increment (ρ := ρ) t a ℓ] with p hp
    exact congrArg f hp
  · filter_upwards [stationary_increment (ρ := ρ) t b ℓ] with p hp
    exact congrArg f hp

theorem sum_gradientGap (a : ℤ) (ℓ : ℕ) (p : Heights × Slice) :
    (∑ i ∈ Finset.range ℓ, gradientGap (a+i) p) =
      outputIncrement a ℓ p - outputIncrement a ℓ (0,p.2) := by
  have he (x : Heights) := Finset.sum_range_sub (fun i : ℕ => evolved x p.2 (a+i)) ℓ
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,← add_assoc,
    Finset.sum_sub_distrib] at he
  simp only [gradientGap,Finset.sum_sub_distrib,outputIncrement]
  exact congrArg₂ (· - ·) (he _) (he _)

variable {P : Measure Heights} [IsProbabilityMeasure P]

theorem IntrinsicCoding.approximation (h : IntrinsicCoding P) (hl : Localized (walkLaw 0)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ R : ℕ, spatialWidth n ≤ R → ∀ a : ℤ, ∀ ℓ : ℕ,
        NormBound (P.prod (clocks n))
          (outputIncrement a ℓ - localIncrement n R a ℓ ∘ Prod.snd) 1
          (ℓ*(A*beta n/spatialWidth n) + 2*(B*beta n*(spatialWidth n/R)^2)) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := hl 1 le_rfl (by norm_num) 2 (by norm_num)
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [ha,hb] with n hn hn' R hr a ℓ
  have hs := NormBound.finset_sum le_rfl (fun i : ℕ => hn (a+i)) (Finset.range ℓ)
  have hu (i) := (localGain_error (hn'.2 R hr) i).comp (flatten_law (P := P) n)
  rw [Finset.card_range] at hs
  simp only [rpow_two] at hu
  rw [two_mul]
  apply (hs.add ((hu (a+ℓ)).sub (hu a) le_rfl) le_rfl).congr
  filter_upwards with p
  have he (i) : walk i 0 = 0 := by simp [walk]
  simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply,sum_gradientGap,
    outputIncrement,localIncrement,localFlat,gain,output,evolved,
    show ∀ x, initial x = fun j => walk j x from fun _ => rfl,he]
  ring

end Response

end
end KPZ
