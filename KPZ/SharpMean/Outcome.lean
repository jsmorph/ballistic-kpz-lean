module

public import KPZ.SharpMean.Close

@[expose] public section

namespace KPZ.SharpMean

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z ξ ξ' q p ε η δ A K M D H C R : ℝ} {t h n : ℝ≥0}
  {x y i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

variable {η₁ ν : Slice}

structure Outcome (t : ℝ≥0) (x : ℤ) (K D H ξ : ℝ) (ω η ν : Slice) : Prop
    extends Panels t x K ω η ν where
  a : Close t D H ξ ω
  b : Close t D H ξ (relabel (Equiv.addRight (2*x)) η)
  c : Close (t+t) D H ξ ν

theorem outcome (ht : 0 < t) (x : ℤ)
    (h : Except (clocks t) (1/20) (Anchor t K))
    (h' : Except (clocks (t+t)) (1/20) (Anchor (t+t) K))
    (g : Except (clocks t) (1/20) (Close t D H ξ))
    (g' : Except (clocks (t+t)) (1/20) (Close (t+t) D H ξ)) :
    ∃ ω η ν, Outcome t x K D H ξ ω η ν := by
  let p := fun ρ : Timeline => ρ (0,t)
  let r := fun ρ : Timeline => ρ (t,(t:ℝ)+t)
  let s := fun ρ : Timeline => ρ (0,(t:ℝ)+t)
  have h₁ : MeasurePreserving p process (clocks t) := Range.full_law t
  have h₂ : MeasurePreserving r process (clocks t) := by
    simpa [r,duration] using clock_law (t:ℝ) ((t:ℝ)+t)
  have h₃ : MeasurePreserving s process (clocks (t+t)) := Range.full_law (t+t)
  have h₄ := (relabel_clocks (Equiv.addRight (2*x)) t).comp h₂
  have hh : Except process (3/10) (fun ρ => Outcome t x K D H ξ (p ρ) (r ρ) (s ρ)) := by
    apply (((((h.and g).pull h₁).and ((h.and g).pull h₄)).and ((h'.and g').pull h₃)).mono
      (by norm_num : (1:ℝ)/20+1/20+(1/20+1/20)+(1/20+1/20) ≤ 3/10)).eventually
    filter_upwards [pasting (NNReal.coe_pos.mpr ht).le
      (le_add_of_nonneg_right t.coe_nonneg)] with ρ he hρ
    exact ⟨⟨he,hρ.1.1.1,hρ.1.2.1,hρ.2.1⟩,hρ.1.1.2,hρ.1.2.2,hρ.2.2⟩
  by_contra! he
  have hx : {ρ | ¬Outcome t x K D H ξ (p ρ) (r ρ) (s ρ)} = Set.univ :=
    Set.eq_univ_of_forall fun ρ => he _ _ _
  rw [Comparison.Endpoint.Except,hx,probReal_univ] at hh
  norm_num at hh

theorem Outcome.errors (h : Outcome t x K D H ξ ω η₁ ν)
    (hm : Within (t+t) (2*x) D) (h₁ : Within t y D) (h₂ : Within t (2*x-y) D)
    (hp : Q0 (t+t) 0 (2*x) ν = Q0 t 0 y ω + Q0 t y (2*x) η₁) :
    B t y + B t (2*x-y) ≤ B (t+t) (2*x) + H*D^ξ*(beta t+beta t+beta (t+t)) := by
  have ha := h.a 0 y (.inl rfl) (by rwa [sub_zero])
  have hb := h.b (y-2*x) 0 (.inr rfl) (by rwa [zero_sub,neg_sub])
  have hc := h.c 0 (2*x) (.inl rfl) (by rwa [sub_zero])
  rw [sub_zero] at ha hc
  rw [Q0_shift,zero_add,sub_add_cancel,zero_sub,neg_sub] at hb
  linarith only [abs_le.mp ha,abs_le.mp hb,abs_le.mp hc,hp]

end
end KPZ.SharpMean
