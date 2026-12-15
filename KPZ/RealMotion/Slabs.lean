module

public import KPZ.RealMotion.Amplitude
public import KPZ.RealMotion.Scale

@[expose] public section

namespace KPZ.RealMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

variable {m T : ℝ≥0}

private theorem rescale (hT : 1 ≤ T) (hn : 1 ≤ n) (hC : 1 ≤ C) (hp : 1 ≤ p)
    (hr : 1 ≤ r) (h : AllPairs q ε C p m (T*n) r ρ) :
    AllPairs q ε (C*(T:ℝ)^p) p m n r ρ := by
  intro a d hl had hu i o R hR
  have hn' := zero_lt_one.trans_le hn
  have hT' : 1 ≤ (T:ℝ) := hT
  have hs (x) := weight_scale hT' hn' (le_mul_of_one_le_left hn'.le hT)
    (by rw [NNReal.coe_mul]) (spanScale a d) x hr
  have hh (x : ℝ) (hx : Comparison.Shape.weight n (spanScale a d) x r ≤ R) :=
    (hs x).trans (mul_le_mul_of_nonneg_left hx T.coe_nonneg)
  have hw : 0 ≤ R := by
    rcases hR with hR|hR <;>
      exact (zero_le_one.trans hr).trans ((weight_ge hn' _ _ _).trans hR)
  apply (h hl had hu i o _ (hR.imp (hh _) (hh _))).mono
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by simpa using rpow_le_rpow_of_exponent_le hT' hp)
        (zero_le_one.trans hC)) hw
  rw [mul_rpow T.coe_nonneg hw,← mul_assoc]

/-- Measurability in the unshifted slab clocks, with no use of times outside
[s−m,s+m], including when the slab is shorter than the reference scale. -/
def Uses (m : ℝ≥0) (s : ℝ) (Y : Timeline → ℝ) :=
  ∀ ρ ξ : Timeline, (∀ a d : ℝ, s-m ≤ a → a < d → d ≤ s+m →
    ρ (a,d) = ξ (a,d)) → Y ρ = Y ξ

/-- Proposition 19.2, simultaneous real-time estimate. The slab has midpoint s,
radius m ≤ T n, and spatial center b. The variable Y depends on countably
many clock restrictions inside that slab. -/
theorem slabs (hq : Cone q) (he : 0 < ε) (he' : ε ≤ 1) (hT : 1 ≤ T) :
    ∃ D p : ℝ, 1 ≤ D ∧ 1 ≤ p ∧ ∀ n : ℝ≥0, 1 ≤ n → ∀ m : ℝ≥0, m ≤ T*n →
      ∀ (b : ℤ) (s : ℝ), ∃ Y : Timeline → ℝ, Measurable Y ∧ Uses m s Y ∧
        (∀ ρ, 1 ≤ Y ρ) ∧ (∀ r : ℝ, process.real {ρ | r < Y ρ} ≤ D*exp (-r)) ∧
        ∀ᵐ ρ ∂process, AllPairs q ε D p m n (Y ρ) (slab m (center b s ρ)) := by
  obtain ⟨v,η,M,hm⟩ := margins Range.estimates.window hq he he'
  obtain ⟨C,p,hC,hp,h⟩ := master Range.estimates hm.larger hm.tol hm.small
  let D := constant C p*(T:ℝ)^p
  have hD : C*exp 1 ≤ D := by
    have hT' : 1 ≤ (T:ℝ) := hT
    have h₁ : C*exp 1 ≤ constant C p := by
      unfold constant
      linarith only [mul_le_mul_of_nonneg_left exp_one_lt_d9.le (zero_le_one.trans hC),
        speed_pos,hC,show 0 < C*(2:ℝ)^p by positivity]
    exact h₁.trans (le_mul_of_one_le_right (by linarith [show 0 < C*exp 1 by positivity])
      (one_le_rpow hT' (zero_le_one.trans hp)))
  have hD' := (le_mul_of_one_le_left (exp_pos _).le hC).trans hD
  refine ⟨D,p,(one_le_exp zero_le_one).trans hD',hp,?_⟩
  intro n hn m hmn b s
  have htn := one_le_mul_of_one_le_of_one_le hT hn
  have hs : (tests m).Countable := (countable_cuts m).mono Set.inter_subset_left
  obtain ⟨F,hF,h₁,ht,h₂⟩ := amplitude hC hp htn (h _ hs _ htn)
  let Y := F ∘ observe m ∘ center b s
  have h₃ := center_law b s
  refine ⟨Y,hF.comp ((measurable_observe m).comp h₃.measurable),?_,fun _ => h₁ _,?_,?_⟩
  · intro ρ ξ hξ
    apply congrArg F
    apply observe_eq
    intro a d ha had hd
    exact congrArg (relabel (Equiv.addRight b)) (hξ (a+s) (d+s)
      (by linarith) (by linarith) (by linarith))
  · intro r
    rcases le_total 1 r with hr|hr
    · have h₄ := measurableSet_lt (measurable_const (a := r)) (hF.comp (measurable_observe m))
      apply le_trans _ (mul_le_mul_of_nonneg_right hD (exp_pos (-r)).le)
      apply le_trans _ (ht r hr)
      exact (h₃.measureReal_preimage h₄.nullMeasurableSet).le
    apply measureReal_le_one.trans
    have h₄ := mul_le_mul_of_nonneg_right hD' (exp_pos (-r)).le
    rw [← exp_add] at h₄
    exact (one_le_exp (by linarith)).trans h₄
  filter_upwards [h₃.quasiMeasurePreserving.ae (sampled m),
    h₃.quasiMeasurePreserving.ae h₂] with ρ hρ h₄
  exact rescale hT hn (hC.trans (constant_ge hC p)) hp (h₁ _)
    (hρ.lift hm hC hp htn (h₁ _) hmn h₄)

end
end KPZ.RealMotion
