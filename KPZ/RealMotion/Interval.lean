module

public import KPZ.RealMotion.Measurable

@[expose] public section

namespace KPZ.RealMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

def Uniform (q ε C p : ℝ) (t : ℝ≥0) (r : ℝ) (ω : Slice) :=
  Master q ε C p {0,(t:ℝ)} t r (fun _ => ω)

theorem uniform (hq : Cone q) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ r : ℝ, 1 ≤ r →
      Except (clocks t) (C*exp (-r)) (Uniform q ε C p t r) := by
  obtain ⟨C,p,hC,hp,h⟩ := master Range.estimates hq he he'
  refine ⟨C,p,hC,hp,fun t ht r hr => ?_⟩
  have hS : ({0,(t:ℝ)} : Set ℝ).Countable := Set.countable_insert.mpr (Set.countable_singleton _)
  apply Range.project
  · exact (measurable_master q ε hS hC hp ht hr).preimage
      (show Measurable (fun ω : Slice => fun _ : Interval => ω) from
        Measurable.of_eval fun _ => measurable_id)
  apply (h _ hS _ ht r hr).imp
  intro ρ hρ a d ha hd hl had hu i o R hR
  have ha' : a = 0 := (Set.mem_insert_iff.mp ha).resolve_right
    (fun h => (had.trans_le hu).ne (Set.mem_singleton_iff.mp h))
  have hd' : d = t := Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp hd).resolve_left
    (fun h => had.ne (ha'.trans h.symm)))
  subst a d
  exact hρ ha hd hl had hu i o R hR

def localWeight (t : ℝ≥0) (r : ℝ) (i : ℤ) := r+log (2+|(i:ℝ)|/spatialWidth t)

theorem Uniform.accurate (h : Uniform q ε C p t r ω)
    (ht : 1 ≤ t) (hr : 1 ≤ r) (hk : k = i ∨ k = o)
    (hz : |(o:ℝ)-i| ≤ q*t) (hg : passageScore i o ω ≠ ⊥) :
    |Q0 t i o ω - shapeCost t i o| ≤ ε*shapeCost t i o +
      C*(3:ℝ)^p*localWeight t r k^p*beta t := by
  have ht' : 0 < (t:ℝ) := (zero_lt_one.trans_le ht : 0 < t)
  have hv : |((o:ℝ)-i)/t| ≤ q := by rwa [abs_div,abs_of_pos ht',div_le_iff₀ ht']
  have hw : Comparison.Shape.weight t t k r ≤ 3*localWeight t r k := by
    unfold Comparison.Shape.weight localWeight
    rw [div_self ht'.ne']
    have h₁ := spatialWidth_pos (zero_lt_one.trans_le ht)
    have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2+1)
    have h₃ := log_two_add (by positivity : 0 ≤ |(k:ℝ)|/spatialWidth t)
    rw [add_right_comm]
    have hx := hr.trans (le_add_of_nonneg_right h₃)
    exact (add_le_add le_rfl h₂).trans (by linarith only [hx])
  have hd : duration 0 t = t := by simp [duration]
  have hs : spanScale 0 t = t := by rw [spanScale,hd,max_eq_right ht]
  have hh : Estimate q ε t (C*(3*localWeight t r k)) (C*(3*localWeight t r k)^p*beta t) i o ω := by
    have hl : -(t:ℝ) ≤ 0 := neg_nonpos.mpr t.coe_nonneg
    have h₁ := @h 0 t (by simp) (by simp) hl ht' le_rfl i o (3*localWeight t r k)
    rw [hd,hs] at h₁
    apply h₁
    rcases hk with rfl|rfl
    · exact Or.inl hw
    exact Or.inr hw
  have h₁ := hh.lower hg
  have h₂ := hh.upper hz
  have hx := spatialWidth_pos (zero_lt_one.trans_le ht)
  have hk' : 0 ≤ localWeight t r k := add_nonneg (zero_le_one.trans hr) (log_two_add (by positivity))
  rw [mul_assoc C ((3:ℝ)^p),← mul_rpow (by norm_num) hk']
  rw [bill_inside hv] at h₁ h₂
  unfold shapeCost
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

end
end KPZ.RealMotion
