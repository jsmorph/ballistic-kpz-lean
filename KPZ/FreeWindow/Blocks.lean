module

public import KPZ.FreeWindow.Safe

@[expose] public section

namespace KPZ.FreeWindow

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

open Intervals ClockPath BoxBounds Records

variable {b m R ε A c a d e f u v q K p : ℝ} {D B : Box} {w : ℝ → Slice}
  {i j : ℤ} {s n k k₀ L : ℕ} {r : History} {π : ℝ → ℤ} {g : ℝ → ℕ}

open Comparison.Endpoint

variable {z H : ℝ}

theorem intervals (hz : 0 ≤ z) (hh : 0 ≤ H)
    (h : ∀ τ : ℝ, 0 ≤ τ → Except process q
      (fun ξ => Safe (clocksAt ξ) b c R m z τ (τ+H))) (s : ℕ) :
    Except process (s*q) (fun ξ => Safe (clocksAt ξ) b c R m (s*z) 0 (s*H)) := by
  induction s with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    apply Comparison.Endpoint.Except.of_ae
    apply Eventually.of_forall
    intro ξ a d π g ha had hd _ _
    have he : a = d := by linarith
    simp [defect,he]
  | succ s ih =>
    rw [Nat.cast_succ,add_mul,add_mul,add_mul,one_mul,one_mul,one_mul]
    exact (ih.and (h _ (by positivity : 0 ≤ s*H))).imp fun _ hv =>
      hv.1.append hv.2 (by positivity) hz

theorem scale (hb : |b| < 1) (hR : 0 < R) (he : 0 < ε) (hq : 0 < q)
    (hm : MeshEstimate b K p) (hf : FastStrip b m) (s : ℕ) (hs : 0 < s) :
    ∀ᶠ k : ℕ in atTop, ∀ k₀ L, Ready b K p k₀ k L → ∀ c : ℝ,
      Except process q (fun ξ => Safe (clocksAt ξ) b c (R*2^k) m (ε*2^k)
        0 (s*((3*L:ℕ):ℝ))) := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hδ : 0 < ε/(2*s) := by positivity
  have hu := free_small (by positivity : 0 < R+2) hb hm hf hδ (div_pos hq hs')
  have hl := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop hδ
  filter_upwards [hu,hl.eventually_ge_atTop (2*|profile b-m*b|)] with k hk hd k₀ L h c
  have ht : R*2^k+2 ≤ (R+2)*2^k := by
    linarith [one_le_pow₀ (n := k) (by norm_num : (1:ℝ) ≤ 2)]
  have h₀ := intervals (by positivity) (Nat.cast_nonneg (3*L)) (b := b) (c := c)
    (fun τ hτ => precise hb ht (hk _ _ h (c+b*τ)) hτ) s
  rw [mul_div_cancel₀ _ hs'.ne'] at h₀
  apply h₀.imp
  intro ξ hv a d π g ha had hd' hp hx
  apply le_trans _ (hv ha had hd' hp hx)
  apply neg_le_neg
  calc
    _ ≤ s*(ε/(2*s)*2^k + ε/(2*s)*2^k) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) hs'.le
    _ = _ := by field_simp; ring

end
end KPZ.FreeWindow
