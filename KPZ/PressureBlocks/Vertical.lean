module

public import KPZ.PressureBlocks.Amplify

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Barrier Calibration Real

namespace Failure

variable {α ρ δ ε γ : ℝ} {F : Failure α ρ} {n : ℕ}

theorem split_vertical (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (ht : 1024 ≤ F.t)
    (hd : 1 ≤ δ*F.t) (hn : 1/8*F.t ≤ (n:ℝ)) (hn' : n ≤ F.m) :
    ∃ h i k : ℕ, 1/32*F.t ≤ (i:ℝ) ∧ 2*i ≤ F.m ∧ h+i+h+(h+i+k) = n ∧
      δ*F.t ≤ h ∧ h ≤ k ∧ (k:ℝ) ≤ 8*δ*F.t ∧ k < F.m := by
  let h := ⌈δ*F.t⌉₊
  let i := n/2-2*h
  let k := h+(n%2)
  have hh₁ : δ*F.t ≤ h := Nat.le_ceil _
  have hh₂ : (h:ℝ) < δ*F.t+1 := Nat.ceil_lt_add_one (mul_pos hδ F.t_pos).le
  have hh₃ : 32*(i:ℝ) ≥ F.t := by
    have h₁ : n ≤ 2*(i+2*h)+1 := by unfold i; omega
    have h₂ : (n:ℝ) ≤ 2*(i+2*h)+1 := by exact_mod_cast h₁
    linarith [mul_le_mul_of_nonneg_right hδ' F.t_pos.le]
  have hi : 0 < i := by exact_mod_cast (by linarith : (0:ℝ) < i)
  have hk : (k:ℝ) ≤ 8*δ*F.t := by
    have : (k:ℝ) ≤ h+1 := by exact_mod_cast (show k ≤ h+1 by unfold k; omega)
    linarith
  refine ⟨h,i,k,by linarith,by unfold i; omega,?_,hh₁,by unfold k; omega,hk,?_⟩
  · unfold i at hi ⊢
    unfold k
    omega
  · have : (k:ℝ) < F.t := by linarith [mul_le_mul_of_nonneg_right hδ' F.t_pos.le]
    unfold t at this
    exact_mod_cast this

theorem vertical_chance (hl : 0 < loss (1/4)) (hα : 0 < α) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1/2) (hε : 0 < ε) :
    ∀ᶠ F in large α ρ, ∀ n : ℕ, 1/8*F.t ≤ (n:ℝ) → n ≤ F.m →
      1/64 ≤ (clocks n).real (offer n 0 0 (ε*F.a)) := by
  let γ := ε/6
  have hγ : 0 < γ := by unfold γ; positivity
  obtain ⟨δ,hδ,hδ',he⟩ := small_fraction hα hγ
  let d := ρ*δ/2
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/2 := by unfold d; nlinarith
  filter_upwards [fixed_half hl hα hρ hd hd' hγ,connector hδ hγ (by positivity) he,
    binWidth_upper hd,tendsto_t.eventually_ge_atTop 1024,
    (tendsto_t.const_mul_atTop hδ).eventually_ge_atTop 1]
    with F hf hc hw ht ht' n hn hn'
  obtain ⟨h,i,k,hi,hi',hs,h₁,h₂,h₃,h₄⟩ := split_vertical hδ hδ' ht ht' hn hn'
  obtain ⟨j,hj⟩ := hf _ hi hi'
  let w := F.binWidth d
  let y := j*w
  have hW : (w:ℝ) ≤ ρ*δ*F.W := by
    rw [show ρ*δ=2*d by unfold d; ring]
    exact hw
  have h₀ (x) (hx : x ∈ cell w 0) :
      1/2 ≤ (clocks h).real (offer h 0 x (γ*F.a)) := by
    apply hc h h₁ ((Nat.cast_le.mpr h₂).trans h₃) (h₂.trans_lt h₄)
    simpa using (cell_dist hx).trans hW
  have h₅ (l : ℕ) (hl : h ≤ l) (hl' : l ≤ k) :
      1/8 ≤ (clocks (h+i+l:ℕ)).real (offer (h+i+l:ℕ) 0 y (ε/2*F.a)) := by
    have hy (x) (hx : x ∈ cell w j) :
        1/2 ≤ (clocks l).real (offer l x y (γ*F.a)) := by
      apply hc l (h₁.trans (Nat.cast_le.mpr hl)) ((Nat.cast_le.mpr hl').trans h₃)
        (hl'.trans_lt h₄)
      rw [abs_sub_comm]
      exact (cell_dist hx).trans hW
    have he := attach_level (n := i) rfl h₀ hy (r := γ*F.a) (w := ε/2*F.a) (by unfold γ; linarith)
    linarith only [hj,he]
  have h₆ := h₅ h le_rfl h₂
  have h₇ := h₅ k h₂ le_rfl
  rw [offer_prob _ 0 y,sub_zero] at h₇
  rw [show |y| = |0-y| by simp,← offer_prob] at h₇
  apply le_trans _ (join_offers hs (x := 0) (y := y) (z := 0)
    (r := ε/2*F.a) (s := ε/2*F.a) (by linarith))
  apply le_trans _ (mul_le_mul h₆ h₇ (by norm_num) measureReal_nonneg)
  norm_num

theorem vertical_half (hl : 0 < loss (1/4)) (hα : 0 < α) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1/2) (hγ : 0 < γ) :
    ∀ᶠ F in large α ρ, ∀ n : ℕ, 1/8*F.t ≤ (n:ℝ) → n ≤ F.m →
      ∀ x : ℤ, 1/2 ≤ (clocks n).real (offer n x x (γ*F.a)) := by
  obtain ⟨ε,hε,h⟩ := amplify hl hα hρ (by norm_num : (0:ℝ)<1/8)
    (by norm_num : (0:ℝ)<1/64) (by norm_num) hγ
  filter_upwards [h,vertical_chance hl hα hρ hρ' hε] with F h he n hn hn' x
  rw [offer_prob,sub_self,abs_zero]
  have hs : ({0} : Box) ⊆ band 0 ((n:ℝ)^2) := by simp
  have hh := h _ hn hn' {0} {0} (Finset.singleton_nonempty _) hs
  rw [Finset.coe_singleton,offers_singleton,offers_singleton] at hh
  exact hh (short_singleton F.W_pos.le _) (short_singleton F.W_pos.le _) (he _ hn hn')

end Failure

end
end KPZ.PressureBlocks
