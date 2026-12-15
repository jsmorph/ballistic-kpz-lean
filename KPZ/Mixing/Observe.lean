module

public import KPZ.Mixing.Products
public import KPZ.Mixing.Coding
public import KPZ.Mixing.Rates
public import KPZ.Response.EndpointCoupling

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Equilibrium Response Real

abbrev Nodes (m : ℕ) := Fin (m+1) → ℝ

structure Test (m : ℕ) where
  run : Nodes m → ℝ
  bounded : ∀ f, |run f| ≤ 1
  lip : LipschitzWith 1 run

variable {m : ℕ} {s : ℝ≥0} {ρ : ProbabilityMeasure Profile}

def nodes (m : ℕ) (a : ℤ) (b : ℝ) (h : Heights) : Nodes m :=
  fun i => (h (a+i.val) - h a) / b

def Test.equilibrium (F : Test m) (ρ : ProbabilityMeasure Profile) (a : ℤ)
    (y : Profile) : ℝ :=
  F.run (nodes m a (Profiles.c ρ m) (fun j => Profiles.value j y))

def Test.flat (F : Test m) (ρ : ProbabilityMeasure Profile) (a : ℤ) (ω : Slice) : ℝ :=
  F.run (nodes m a (Profiles.c ρ m) (evolved 0 ω))

theorem Test.stationary (F : Test m) (ρ : ProbabilityMeasure Profile) (a : ℤ) :
    UnitBound (F.equilibrium ρ a) := by
  refine ⟨F.lip.continuous.measurable.comp (Measurable.of_eval fun i => ?_),fun _ => F.bounded _⟩
  exact ((Profiles.continuous_value _).measurable.sub
    (Profiles.continuous_value _).measurable).div_const _

theorem Test.fresh (F : Test m) (ρ : ProbabilityMeasure Profile) (a : ℤ) :
    UnitBound (F.flat ρ a) := by
  have h (j) := (measurable_evolved j).comp (show
    Measurable (fun ω : Slice => ((0:Heights),ω)) by fun_prop)
  refine ⟨F.lip.continuous.measurable.comp (Measurable.of_eval fun i => ?_),fun _ => F.bounded _⟩
  exact ((h _).sub (h _)).div_const _

def input (p : Profile × Slice) := (realSlopes p.1,p.2)

theorem input_law (ρ : ProbabilityMeasure Profile) (s : ℝ≥0) :
    MeasurePreserving input (coupling ρ s) ((stationaryLaw ρ).prod (clocks s)) :=
  (realSlopes_law ρ).prod (MeasurePreserving.id _)

theorem Test.node_error (F : Test m) (hρ : StationarySlopes ρ) (hm : 0 < m)
    (a : ℤ) (p : Profile × Slice) (hω : Regular p.2) :
    |F.equilibrium ρ a (advance p.1 p.2) - F.flat ρ a p.2| ≤
      (∑ i ∈ Finset.range m, |gradientGap (a+i) (input p)|) / Profiles.c ρ m := by
  have hc := c_pos hρ hm
  unfold Test.equilibrium Test.flat
  rw [← Real.dist_eq]
  apply (F.lip.dist_le_mul _ _).trans
  rw [NNReal.coe_one,one_mul]
  apply (dist_pi_le_iff (by positivity)).mpr
  intro j
  have he : Profiles.value (a+j.val) (advance p.1 p.2) - Profiles.value a (advance p.1 p.2) =
      outputIncrement a j.val (input p) := by
    simp only [Profiles.value,advance,pin_gradient,Int.cast_sub,outputIncrement,input,evolved_pin hω]
    ring
  rw [Real.dist_eq,nodes,nodes,he,← sub_div,abs_div,abs_of_pos hc]
  apply div_le_div_of_nonneg_right _ hc.le
  change |outputIncrement a j.val (input p) - outputIncrement a j.val (0,(input p).2)| ≤ _
  rw [← sum_gradientGap]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_of_lt_succ j.isLt)) (fun _ _ _ => abs_nonneg _)

def current (p : Profile × Slice) := advance p.1 p.2

theorem Test.gradient_error (F : Test m) (hρ : StationarySlopes ρ) (hm : 0 < m)
    (a : ℤ) {K : ℝ} (h : ∀ i : ℤ,
      NormBound ((stationaryLaw ρ).prod (clocks s)) (gradientGap i) 1 K) :
    error (coupling ρ s) (F.equilibrium ρ a ∘ current) (F.flat ρ a ∘ Prod.snd) ≤
      m*K / Profiles.c ρ m := by
  have h₁ := (F.stationary ρ a).comp measurable_advance
  have h₂ := (F.fresh ρ a).comp (measurable_snd (α := Profile))
  have hi := ((h₁.integrable (coupling ρ s)).sub (h₂.integrable _)).abs
  have hn := NormBound.finset_sum le_rfl
    (fun i : ℕ => ((h (a+i)).comp (input_law ρ s)).abs) (Finset.range m)
  rw [Finset.card_range] at hn
  have he := hn.finite.integrable le_rfl
  have hω : ∀ᵐ p ∂coupling ρ s, Regular p.2 := Measure.quasiMeasurePreserving_snd.ae (regular_ae _)
  apply le_trans (integral_mono_ae hi (he.div_const (Profiles.c ρ m))
    (hω.mono fun p hp => F.node_error hρ hm a p hp))
  rw [integral_div]
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans (hn.mean le_rfl))
    (Profiles.c_nonneg _ _)


theorem gradient (hρ : StationarySlopes ρ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ s : ℝ≥0, 1 ≤ s → ∀ m : ℕ, 0 < m → (m:ℝ) ≤ spatialWidth s →
      ∀ a : ℤ, ∀ F : Test m,
      error (coupling ρ s) (F.equilibrium ρ a ∘ current) (F.flat ρ a ∘ Prod.snd) ≤
        C*((m:ℝ)/spatialWidth s)^η := by
  obtain ⟨A,hA,h⟩ := coding hρ
  obtain ⟨B,η,hB,hη,hb⟩ := normalized_rate hρ
  refine ⟨A*B,η,by positivity,hη,fun s hs m hm hw a F => ?_⟩
  apply (F.gradient_error hρ hm a (h s hs)).trans
  rw [mul_assoc A B]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb s hs m hm hw) hA.le)
  exact le_of_eq (by ring)

end
end KPZ.Mixing
