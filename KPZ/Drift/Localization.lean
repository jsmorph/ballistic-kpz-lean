module

public import KPZ.Drift.Basic

@[expose] public section

namespace KPZ.Drift

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T : ℝ≥0} {w : Pair}

open Geodesics

theorem linear (hs : Sublinear f) (hg : LipschitzWith A g) :
    ∃ B K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, (f+g) x ≤ B + K*|x| := by
  obtain ⟨B,_,hb⟩ := hs 1 zero_lt_one
  refine ⟨B+g 0,1+A,by positivity,fun x => ?_⟩
  have hh := hg.dist_le_mul x 0
  rw [Real.dist_eq,Real.dist_eq,sub_zero] at hh
  rw [ContinuousMap.add_apply]
  linarith only [(le_abs_self _).trans hh,(le_abs_self _).trans (hb x)]

theorem cutoff (τ : Time) (h : Free.Coercive η (Laws.reverseField w.2)) (hη : 0 < η)
    (hK : 0 ≤ K) (hs : ∀ x : ℝ, w.1 x ≤ b + K*|x|) (N : ℕ) :
    ∃ m : ℕ, ∀ x y : ℝ, m ≤ |x| → |y| ≤ N → offer τ w y x ≤ offer τ w y 0 := by
  obtain ⟨H,hH⟩ := (interiors (neg_neg_of_pos τ.property) (N:ℝ) (N:ℝ)).exists
  obtain ⟨c,hc,R,hR⟩ := h H hH.size
  obtain ⟨D,hD⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hη).eventually_ge_atTop
    ((K+1)/c))
  have hf : Continuous (fun y => offer τ w y 0) := by fun_prop
  obtain ⟨L,hL⟩ := isCompact_Icc.bddBelow_image
    (hf.continuousOn (s := Icc (-(N:ℝ)) N))
  obtain ⟨m,hm⟩ := exists_nat_ge (max (D+N) (b+R+(K+1)*N-L))
  refine ⟨m,fun x y hx hy => ?_⟩
  have hl : L ≤ offer τ w y 0 := hL ⟨y,abs_le.mp hy,rfl⟩
  have hi : |y| < H := lt_of_le_of_lt (hy.trans (le_abs_self _)) hH.first
  have hy' : Interior H (-τ.val) 0 y y := ⟨hH.size,hH.left,hH.right,hH.gap,hi,hi⟩
  have hxy : |x| ≤ |x-y| + N := by
    have hh := abs_add_le (x-y) y
    rw [sub_add_cancel] at hh
    exact hh.trans (add_le_add_right hy _)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hm.trans hx)
  have ha := (div_le_iff₀' hc).mp (hD |x-y| (by linarith))
  have hp : (K+1)*|x-y| ≤ c*|x-y|^(1+η) := by
    rw [rpow_add_of_nonneg (abs_nonneg _) zero_le_one hη.le,rpow_one]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans_eq (by ring)
  apply le_trans _ hl
  rw [reverse_offer]
  linarith only [hR hy' x,hs x,h₂,hp,mul_le_mul_of_nonneg_left hxy
    (add_nonneg hK zero_le_one)]

theorem localize (τ : Time) (h : Free.Coercive η (Laws.reverseField w.2)) (hη : 0 < η)
    (hK : 0 ≤ K) (hs : ∀ x : ℝ, w.1 x ≤ b + K*|x|) : localized τ w := by
  intro N
  obtain ⟨m,hm⟩ := cutoff τ h hη hK hs N
  refine ⟨m,fun n hn y hy => le_antisymm (restricted_le ?_) (restricted_mono hn _ _ _)⟩
  intro x _
  rcases le_total |x| m with hx|hx
  · exact le_restricted _ _ _ hx
  exact (hm x y hx hy).trans (le_restricted _ _ _ (by simp))

theorem optimized (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν) :
    ∀ᵐ w ∂(σ.prod ν : Measure Pair), ∀ (τ : Time) (g : Line) {A : ℝ≥0},
      LipschitzWith A g → localized τ (addDrift g w) := by
  obtain ⟨η,hη,h⟩ := hl.coercivity
  rw [ProbabilityMeasure.toMeasure_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (sublinear hρ hl),
    Measure.quasiMeasurePreserving_snd.ae (hl.field.reversal.quasiMeasurePreserving.ae h)]
    with w hs hf τ g A hg
  obtain ⟨B,K,hK,hB⟩ := linear hs hg
  exact localize τ hf hη hK hB

end
end KPZ.Drift
