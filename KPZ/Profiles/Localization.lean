module

public import KPZ.Profiles.Transfer

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

open Interpolation Set
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
variable {α d h l r u₁ u₂ : ℝ} {i : ℤ} {p₀ : ℝ≥0∞} {κ : ℕ → ℕ} {ν : FieldLaw}

open scoped Intrinsic
variable {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time}

variable {p₁ : Pair} {F : Intrinsic.Passage} {f : Line}

open Geodesics

theorem reverse_offer (τ : Time) (p₁ : Pair) (y x : ℝ) :
    offer τ p₁ y x = p₁.1 x + fieldAt (Laws.reverseField p₁.2) (-τ.val) 0
      (neg_neg_of_pos τ.property) y x := by
  simp [offer,fieldAt,Laws.reverseField,Laws.invert]

theorem cutoff (τ : Time) (h : Free.Coercive η (Laws.reverseField p₁.2)) (hη : 0 < η)
    (hs : Sublinear p₁.1) (N : ℕ) :
    ∃ m : ℕ, ∀ x y : ℝ, m ≤ |x| → |y| ≤ N → offer τ p₁ y x ≤ offer τ p₁ y 0 := by
  obtain ⟨K,hK⟩ := (interiors (neg_neg_of_pos τ.property) (N:ℝ) (N:ℝ)).exists
  obtain ⟨c,hc,R,hR⟩ := h K hK.size
  obtain ⟨B,_,hb⟩ := hs (c/2) (half_pos hc)
  have hf : Continuous (fun y => offer τ p₁ y 0) := by fun_prop
  obtain ⟨L,hL⟩ := isCompact_Icc.bddBelow_image
    (hf.continuousOn (s := Icc (-(N:ℝ)) N))
  obtain ⟨m,hm⟩ := exists_nat_ge (max ((N:ℝ)+1) ((B+R+c*N-L)/(c/2)))
  refine ⟨m,fun x y hx hy => ?_⟩
  have hl : L ≤ offer τ p₁ y 0 := hL ⟨y,abs_le.mp hy,rfl⟩
  have hi : |y| < K := lt_of_le_of_lt (hy.trans (le_abs_self _)) hK.first
  have hy' : Interior K (-τ.val) 0 y y := ⟨hK.size,hK.left,hK.right,hK.gap,hi,hi⟩
  have hxy : |x| ≤ |x-y| + N := by
    have hh := abs_add_le (x-y) y
    rw [sub_add_cancel] at hh
    exact hh.trans (add_le_add_right hy _)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hm.trans hx)
  have ha := rpow_le_rpow_of_exponent_le (show 1 ≤ |x-y| by linarith)
    (show (1:ℝ) ≤ 1+η by linarith)
  rw [rpow_one] at ha
  apply le_trans _ hl
  rw [reverse_offer]
  linarith only [hR hy' x,(le_abs_self _).trans (hb x),(div_le_iff₀ (half_pos hc)).mp h₂,
    mul_le_mul_of_nonneg_left (hxy.trans (add_le_add_left ha _)) hc.le]

theorem localize (τ : Time) (h : Free.Coercive η (Laws.reverseField p₁.2)) (hη : 0 < η)
    (hs : Sublinear p₁.1) : localized τ p₁ := by
  intro N
  obtain ⟨m,hm⟩ := cutoff τ h hη hs N
  refine ⟨m,fun n hn y hy => le_antisymm (restricted_le ?_) (restricted_mono hn _ _ _)⟩
  intro x _
  rcases le_total |x| m with hx|hx
  · exact le_restricted _ _ _ hx
  exact (hm x y hx hy).trans (le_restricted _ _ _ (by simp))

theorem sublinear_zero : Sublinear 0 :=
  fun _ h => ⟨0,le_rfl,fun _ => by simp; positivity⟩

def flatten (p₁ : Pair) : Pair := (0,p₁.2)

@[fun_prop]
theorem continuous_flatten : Continuous flatten := continuous_const.prodMk continuous_snd

theorem optimized (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν) :
    ∀ᵐ p₁ ∂(σ.prod ν : Measure Pair), ∀ τ : Time,
      localized τ p₁ ∧ localized τ (flatten p₁) := by
  obtain ⟨η,hη,h⟩ := hl.coercivity
  rw [ProbabilityMeasure.toMeasure_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (sublinear hρ hl),
    Measure.quasiMeasurePreserving_snd.ae (hl.field.reversal.quasiMeasurePreserving.ae h)]
    with p₁ hs hf
  exact fun τ => ⟨localize τ hf hη hs, localize τ hf hη sublinear_zero⟩

end
end KPZ.Profiles
