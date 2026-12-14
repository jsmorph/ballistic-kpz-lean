module

public import KPZ.FoldedStep

@[expose] public section

namespace KPZ

open MeasureTheory Real Filter
open scoped NNReal ENNReal
noncomputable section

theorem history_atom (t : ℝ≥0) {B : Box} {r : History} (hr : ∀ x ∈ r, x ∈ B) :
    historyLaw B t {r} = weight B.card t r.length := by
  have hs (n : ℕ) :
      (∑ u ∈ words B n, Measure.dirac u) {r} = if r.length = n then (1 : ℝ≥0∞) else 0 := by
    rw [sum_apply]
    simp only [Measure.dirac_apply,Set.indicator,Set.mem_singleton_iff,Pi.one_apply]
    rw [Finset.sum_ite_eq']
    have he : r ∈ words B n ↔ r.length = n := mem_words.trans ⟨And.left,fun h => ⟨h,hr⟩⟩
    simp only [he]
  rw [historyLaw,Measure.sum_apply _ (measurableSet_singleton _)]
  simp only [smul_apply,smul_eq_mul,hs]
  rw [tsum_eq_single r.length]
  · simp
  intro n hn
  simp [Ne.symm hn]

namespace Folded

variable {W : ℕ} [NeZero W] {X : Fin W → ℤ}

def sites (X : Fin W → ℤ) := Finset.univ.image X

def wins (X : Fin W → ℤ) (i : Fin W) := {ω : Slice | ω (sites X) = [X i]}

omit [NeZero W] in
theorem wins_measurable (X : Fin W → ℤ) (i : Fin W) : MeasurableSet (wins X i) :=
  (measurableSet_singleton _).preimage (measurable_pi_apply _)

def singleMass (W : ℕ) (t : ℝ≥0) := exp (-(W : ℝ)*t) * t

theorem wins_mass (hX : Representatives X) (t : ℝ≥0) (i : Fin W) :
    (clocks t).real (wins X i) = singleMass W t := by
  have he := (clocks_in t (sites X)).measure_preimage (s := {[X i]})
    (measurableSet_singleton _).nullMeasurableSet
  change (clocks t (wins X i)).toReal = _
  rw [show clocks t (wins X i) = _ from he,history_atom t (by simp [sites])]
  have hc : (sites X).card = W := by
    rw [sites,Finset.card_image_of_injective _ hX.injective,Finset.card_univ,Fintype.card_fin]
  simp only [weight,hc,List.length_singleton,pow_one,Nat.factorial_one,Nat.cast_one,div_one]
  exact ENNReal.toReal_ofReal (by positivity)

def changeValue (X : Fin W → ℤ) (f : Fin W → ℝ) (ω : Slice) :=
  ∑ i, (wins X i).indicator (fun _ => f i) ω

theorem change_eq (hX : Representatives X) (f : Fin W → ℝ) {ω : Slice} {i : Fin W}
    (hi : ω ∈ wins X i) : changeValue X f ω = f i := by
  rw [changeValue,Finset.sum_eq_single i,Set.indicator_of_mem hi]
  · intro j _ hne
    apply Set.indicator_of_notMem
    intro hj
    have he : [X j] = [X i] := Eq.trans (Eq.symm hj) hi
    exact hne (hX.injective (List.singleton_inj.mp he))
  simp

omit [NeZero W] in
theorem change_zero (f : Fin W → ℝ) {ω : Slice} (h : ¬∃ i, ω ∈ wins X i) :
    changeValue X f ω = 0 :=
  Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (fun hi => h ⟨i,hi⟩) _

omit [NeZero W] in
theorem change_integrable (X : Fin W → ℤ) (f : Fin W → ℝ) (t : ℝ≥0) :
    Integrable (changeValue X f) (clocks t) :=
  integrable_finsetSum _ fun i _ => (integrable_const (f i)).indicator (wins_measurable _ _)

theorem change_integral (hX : Representatives X) (f : Fin W → ℝ) (t : ℝ≥0) :
    (∫ ω, changeValue X f ω ∂clocks t) = singleMass W t * ∑ i, f i := by
  unfold changeValue
  rw [integral_finsetSum _ (fun i _ => (integrable_const (f i)).indicator (wins_measurable _ _)),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_indicator (wins_measurable _ _),setIntegral_const,smul_eq_mul,wins_mass hX]

end Folded
end
end KPZ
