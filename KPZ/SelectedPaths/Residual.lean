module

public import KPZ.SelectedPaths.Crossing
public import KPZ.Junction.Mean

@[expose] public section

namespace KPZ.SelectedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω : Inputs} {u M a ε δ H p K : ℝ}
  {U : Ultrafilter ℕ} {C : ℕ → Setup}

variable {x y : Point}

private theorem short (hs : Spacing J P) (c : Setup)
    (ht : (J:ℤ) ≤ y.1-x.1) (hl : (y.1-x.1).toNat ≤ D)
    (hx : 2*|y.2-x.2| ≤ y.1-x.1) :
    ∀ᵐ ω ∂inputs c.Λ, c.residual P y ω - c.residual P x ω ≤
      Realize.funds c P y (2*D) ω := by
  filter_upwards [c.balance_le] with ω hw
  obtain ⟨q,w,hq,hu,_⟩ := Realize.final_leg c hs ht hl hx ω
  exact (hw _ _ _ _ hq).trans hu

theorem residual_difference (hs : Spacing J P) (c : Setup) (hd : Lattice.distance x y ≤ D) :
    (∫ ω, |c.residual P x ω - c.residual P y ω| ∂inputs c.Λ) ≤
      2*(chainBound P*(2*(4*D+J)+1)) := by
  let z : Point := (x.1+3*D+J,x.2)
  let t := 4*D+J
  have hh := distance_bounds.mp hd
  rw [abs_le,abs_le] at hh
  have hx := short (x := x) (y := z) (D := t) hs c
    (by unfold z; simp only; omega) (by unfold z t; simp only; omega)
    (by unfold z; simp only [sub_self,abs_zero]; omega)
  have hy := short (x := y) (y := z) (D := t) hs c
    (by unfold z; simp only; omega) (by unfold z t; simp only; omega)
    (by unfold z; simp only; rw [abs_eq_max_neg]; omega)
  obtain ⟨hi,he⟩ := Realize.funds_mean c P z (2*t)
  have h₁ := (c.residual_regular P z).int.sub (c.residual_regular P x).int
  have h₂ := (c.residual_regular P z).int.sub (c.residual_regular P y).int
  have h₃ := (c.residual_regular P x).int.sub (c.residual_regular P y).int
  have h := integral_mono_ae h₃.abs (((hi.const_mul 2).sub h₁).sub h₂) (by
    filter_upwards [hx,hy] with ω hx hy
    simp only [Pi.sub_apply]
    exact abs_le.mpr ⟨by linarith only [hx],by linarith only [hy]⟩)
  rw [integral_sub' ((hi.const_mul 2).sub h₁) h₂,integral_sub' (hi.const_mul 2) h₁,
    integral_const_mul] at h
  simp only [Pi.sub_apply] at h
  rw [c.junction_mean,c.junction_mean,sub_zero,sub_zero] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  simp only [t,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

theorem residual_tail (hs : Spacing J P) (hp : 0 < p) :
    ∃ K > (0:ℝ), ∀ᶠ T : ℕ in atTop, ∀ (c : Setup) (x y : Point),
      Lattice.distance x y ≤ 20*T →
      (inputs c.Λ).real {ω | K*T < c.residual P x ω - c.residual P y ω} ≤ p := by
  let K := 400*chainBound P/p
  have hK : 0 < K := by have := chainBound_pos P; unfold K; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (J+1)] with T hT c x y hxy
  have hi := ((c.residual_regular P x).int.sub (c.residual_regular P y).int).abs
  apply le_trans (b := (inputs c.Λ).real {ω | K*T ≤ |c.residual P x ω - c.residual P y ω|})
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω h
    exact le_trans (show K*T ≤ c.residual P x ω - c.residual P y ω from le_of_lt h)
      (le_abs_self _)
  have ht : 0 < T := by omega
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < K*T by positivity)).mp
  apply (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hi _).trans
  apply (residual_difference hs c hxy).trans
  have hv : (J:ℝ)+1 ≤ T := by exact_mod_cast hT
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_right_comm K _ p,show K*p = 400*chainBound P from
    div_mul_cancel₀ _ hp.ne']
  linarith only [mul_le_mul_of_nonneg_left hv (chainBound_pos P).le,
    mul_pos (chainBound_pos P) (Nat.cast_pos.mpr ht),chainBound_pos P]

end
end KPZ.SelectedPaths
