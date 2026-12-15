module

public import KPZ.Superlinear.Contact

@[expose] public section

namespace KPZ.Superlinear

open MeasureTheory Filter Topology Real
open Fields Calibration Fields.Contact PressureBlocks PressureBlocks.Dyad
open scoped NNReal ENNReal
noncomputable section

variable {α p q x y ε K : ℝ} {i j : ℕ}

variable {L : ℝ} {N G : ℕ}

theorem interpolate (A : Setup α) (hL : 0 < L)
    (h₁ : 2^G * (L*p) ≤ price α N)
    (h₂ : L * (2^(G+1)*(L*p)) ≤ q) (hp : 0 < p) :
    ∃ j : ℕ, N ≤ j ∧ 2^G * (L*p) ≤ price α j ∧ L * price α j ≤ q := by
  classical
  have hq := lt_of_lt_of_le (by positivity) h₂
  have h : ∃ j : ℕ, N ≤ j ∧ price α j ≤ q/L :=
    ((eventually_ge_atTop N).and
      ((price_limit A.half).eventually_le_const (div_pos hq hL))).exists
  obtain ⟨hn,hh⟩ := Nat.find_spec h
  refine ⟨Nat.find h,hn,?_,(le_div_iff₀' hL).mp hh⟩
  rcases hn.eq_or_lt with he|he
  · rwa [← he]
  let j := Nat.find h - 1
  have hj : j+1 = Nat.find h := Nat.sub_add_cancel (by omega)
  have hlo : q/L < price α j := by
    by_contra! ht
    have := Nat.find_min' h (m := j) ⟨by omega,ht⟩
    omega
  have hu := ((le_div_iff₀' hL).mpr h₂).trans (hlo.le.trans (price_step A.alpha j 1))
  rwa [pow_succ',mul_assoc,pow_one,hj,mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)] at hu

theorem prices (A : Setup α) (hs : BoundedGaps (Touch α))
    (hl : ∀ u : ℝ, 0 < u → u ≤ 1 → 0 < loss u) (h : ¬ SuperlinearLoss)
    (N : ℕ) (hL : 1 ≤ L) (hε : 0 < ε) :
    ∃ (i : ℕ) (p q : ℝ), N ≤ i ∧ Touch α i ∧ 0 < p ∧ L*p ≤ price α i ∧
      L*price α i ≤ q ∧ slope q ≤ (1+ε)*slope p := by
  obtain ⟨G,hG⟩ := hs
  obtain ⟨M,h₀⟩ := eventually_atTop.1 hG
  let m := max N M
  have hL' := zero_lt_one.trans_le hL
  have ht := price_pos α m
  obtain ⟨K,hK⟩ := exists_gt (max 1 (max (2^G*L*loss 1/price α m) (L*(2^(G+1)*L))))
  simp only [max_lt_iff] at hK
  obtain ⟨hK₁,hK₂,hK₃⟩ := hK
  have hf : ¬ ∀ p : ℝ, 0 < p → K*p ≤ loss 1 → (1+ε)*slope p ≤ slope (K*p) :=
    fun H => h (slope_power hl hK₁ (by linarith) H)
  push Not at hf
  obtain ⟨p,hp,hp',hh⟩ := hf
  have h₁ : 2^G * (L*p) ≤ price α m := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans hK₁)
    rw [div_lt_iff₀ ht] at hK₂
    apply le_trans _ hK₂.le
    convert mul_le_mul_of_nonneg_left hp' (by positivity : (0:ℝ) ≤ 2^G*L) using 1
    ring
  have h₂ : L * (2^(G+1)*(L*p)) ≤ K*p := by
    rw [← mul_assoc (2^(G+1):ℝ),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hK₃.le hp.le
  obtain ⟨j,hj,hj',hq⟩ := interpolate A hL' h₁ h₂ hp
  obtain ⟨i,hi,hi',hc⟩ := h₀ j ((le_max_right _ _).trans hj)
  refine ⟨i,p,K*p,(le_max_left _ _).trans (hj.trans hi),hc,hp,?_,?_,hh.le⟩
  · have hstep := hj'.trans (price_step A.alpha j G)
    exact (le_of_mul_le_mul_left hstep (by positivity)).trans
      (price_anti (A.half.trans (by norm_num)) hi')
  exact (mul_le_mul_of_nonneg_left (price_anti (A.half.trans (by norm_num)) hi) hL'.le).trans hq

end
end KPZ.Superlinear
