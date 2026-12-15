module

public import KPZ.Response.ShortGradients
public import KPZ.Response.Truncation

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Fields Calibration

namespace Truncation

def scale (n : ℝ≥0) := (log (n:ℝ))^2

def sites (n : ℝ≥0) : Box := window 0 ⌊(n:ℝ)^4⌋₊

def enlarged (n : ℝ≥0) : Box := window 0 (⌊(n:ℝ)^4⌋₊+2)

def badSlope (n : ℝ≥0) (D : ℝ) : Set Slice :=
  ⋃ x ∈ enlarged n, ⋃ y ∈ enlarged n,
    {ω | |(y:ℝ)-x| ≤ 2 ∧ ω ∈ freeDrop x y D}

variable {n s : ℝ≥0} {D A b q : ℝ} {x y : ℤ}

theorem scale_tendsto : Tendsto scale atTop atTop :=
  (tendsto_pow_atTop (show 2 ≠ (0:ℕ) by decide)).comp
    (tendsto_log_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id))

theorem mem_sites : x ∈ sites n ↔ (x.natAbs:ℝ) ≤ (n:ℝ)^4 := by
  rw [sites,mem_window,sub_zero,Nat.le_floor_iff (by positivity)]

theorem mem_enlarged (hx : x ∈ sites n) (hy : x-2 ≤ y ∧ y ≤ x+2) : y ∈ enlarged n := by
  rw [sites,mem_window] at hx
  rw [enlarged,mem_window]
  omega

theorem enlarged_card (hn : 1 ≤ (n:ℝ)) : ((enlarged n).card:ℝ) ≤ 7*(n:ℝ)^4 := by
  rw [enlarged, window_card]
  push_cast
  linarith only [Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^4),one_le_pow₀ hn (n := 4)]

theorem badSlope_measurable (n : ℝ≥0) (D : ℝ) : MeasurableSet (badSlope n D) := by
  apply Finset.measurableSet_biUnion
  intro x _
  apply Finset.measurableSet_biUnion
  exact fun y _ => (MeasurableSet.const _).inter (freeDrop_measurable _ _ _)

theorem slope_le {ω : Slice} (h : ω ∉ badSlope n D) (hx : x ∈ sites n)
    (hy : x-2 ≤ y ∧ y ≤ x+2) : |flatLevel x ω - flatLevel y ω| ≤ D := by
  have hu := mem_enlarged hx (y := x) (by omega)
  have hv := mem_enlarged hx hy
  have hd : |(y:ℝ)-x| ≤ 2 := by
    rw [← Int.cast_sub,← cast_abs_int]
    exact_mod_cast (show (y-x).natAbs ≤ 2 by omega)
  have h₁ : ω ∉ freeDrop x y D :=
    fun he => h (Set.mem_biUnion hu (Set.mem_biUnion hv ⟨hd,he⟩))
  have h₂ : ω ∉ freeDrop y x D :=
    fun he => h (Set.mem_biUnion hv (Set.mem_biUnion hu ⟨by rwa [abs_sub_comm],he⟩))
  simp only [freeDrop,Set.mem_ofPred_eq,not_lt] at h₁ h₂
  rw [abs_le,flatLevel,flatLevel]
  exact ⟨by linarith,h₁⟩

theorem slope_bound (hn : 1 ≤ (n:ℝ)) (hs : (s:ℝ) ≤ (n:ℝ)^2) (hA : 1 ≤ A)
    (h : ∀ i j : ℤ, |(j:ℝ)-i| ≤ 2 →
      (clocks s).real (freeDrop i j D) ≤ A*(1+s)*exp (-scale n)) :
    (clocks s).real (badSlope n D) ≤ 98*A*(n:ℝ)^10*exp (-scale n) := by
  let E := fun i j : ℤ => {ω | |(j:ℝ)-i| ≤ 2 ∧ ω ∈ freeDrop i j D}
  let B := A*(1+s)*exp (-scale n)
  have hA₀ := zero_lt_one.trans_le hA
  have hg (i j : ℤ) : (clocks s).real (E i j) ≤ B := by
    by_cases hij : |(j:ℝ)-i| ≤ 2
    · exact (measureReal_mono (s₁ := E i j) (s₂ := freeDrop i j D) (fun _ hω => hω.2)).trans (h i j hij)
    · simp [E,hij]
      unfold B
      positivity
  have hh (i : ℤ) : (clocks s).real (⋃ j ∈ enlarged n, E i j) ≤ (enlarged n).card*B := by
    apply (measureReal_biUnion_finset_le _ (E i)).trans
    simpa using Finset.sum_le_sum (s := enlarged n) (fun j _ => hg i j)
  refine (measureReal_biUnion_finset_le (enlarged n) (fun i => ⋃ j ∈ enlarged n, E i j)).trans
    ((Finset.sum_le_sum (fun i _ => hh i)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  unfold B
  have hs' : 1+(s:ℝ) ≤ 2*(n:ℝ)^2 := by linarith [one_le_pow₀ hn (n := 2)]
  calc
    _ ≤ 7*(n:ℝ)^4 * (7*(n:ℝ)^4 * (A*(2*(n:ℝ)^2)*exp (-scale n))) := by
      have := enlarged_card hn
      gcongr
    _ = _ := by ring

private theorem scale_bound (hA : 1 ≤ A) (hq : 0 < q) (hb : 2*q+1 ≤ b)
    (hn : 4+3*A ≤ log (n:ℝ)) : 4+3*(A*(scale n)^q) ≤ (log (n:ℝ))^b := by
  have hl : 1 ≤ log (n:ℝ) := by linarith
  have hs : 1 ≤ (scale n)^q := one_le_rpow (one_le_pow₀ hl) hq.le
  calc
    _ ≤ (scale n)^q * log (n:ℝ) := by
      linarith only [hs,mul_le_mul_of_nonneg_left hn (zero_le_one.trans hs)]
    _ = (log (n:ℝ))^(2*q+1) := by
      rw [scale,← rpow_natCast_mul (zero_le_one.trans hl),rpow_add (zero_lt_one.trans_le hl)]
      norm_num
    _ ≤ _ := rpow_le_rpow_of_exponent_le hl hb

theorem slope_control (ha : AngularContraction) (hc : Fields.CenteredTail) (hg : BetaGrowth)
    (hs : SuperlinearLoss) :
    ∃ b₀ C : ℝ, 0 < b₀ ∧ 1 ≤ C ∧ ∀ᶠ n : ℝ≥0 in atTop, ∃ D : ℝ, 0 ≤ D ∧
      (∀ b : ℝ, b₀ ≤ b → 4+3*D ≤ (log (n:ℝ))^b) ∧
      ∀ s : ℝ≥0, (s:ℝ) ≤ (n:ℝ)^2 →
        (clocks s).real (badSlope n D) ≤ C*(n:ℝ)^10*exp (-scale n) := by
  obtain ⟨A,q,hA,hq,h⟩ := short_gradient_tail ha hc hg hs
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  refine ⟨2*q+1,98*A,by positivity,by linarith,?_⟩
  filter_upwards [ht.eventually_ge_atTop 1,(tendsto_log_atTop.comp ht).eventually_ge_atTop (4+3*A),
    scale_tendsto.eventually h] with n hn hn' h
  have hA₀ := zero_lt_one.trans_le hA
  refine ⟨A*(scale n)^q,by unfold scale; positivity,fun _ hb => scale_bound hA hq hb hn',?_⟩
  exact fun s hs => slope_bound hn hs hA (h s)

end Truncation

end Response

end
end KPZ
