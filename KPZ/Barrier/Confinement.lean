module

public import KPZ.Barrier.Interpolation
public import KPZ.Barrier.Potential

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Calibration

variable {n i j m L : ℕ} {ω : Sample n} {Z : Zone} {x y l u : ℤ}
  {E c d s t : ℝ}

theorem compressed_cost (hm : 0 < (m:ℝ)) (ht : 10000*(m:ℝ) ≤ t) (hs : s = t-160*m)
    (hd : 0 ≤ d) (hd' : d ≤ t/2) :
    d/s ≤ 5/8 ∧ s * loss (d/s) ≤ t * loss (d/t) + 3200*m := by
  have hs' : 0 < s := by linarith
  have ht' : 0 < t := by linarith
  have h₁ : d/t ≤ 1/2 := by rw [div_le_iff₀ ht']; linarith
  have h₂ : d/s ≤ 5/8 := by rw [div_le_iff₀ hs']; linarith
  have h₃ : d/t ≤ d/s := div_le_div_of_nonneg_left hd hs' (by linarith)
  have h₄ : s * |d/s-d/t| ≤ 80*m := by
    rw [abs_of_nonneg (sub_nonneg.mpr h₃),mul_sub,mul_div_cancel₀ _ hs'.ne',hs,
      sub_mul,mul_div_cancel₀ _ ht'.ne']
    linarith only [mul_le_mul_of_nonneg_left h₁ hm.le]
  have h₅ : |d/t| ≤ 3/4 := by rw [abs_of_nonneg (div_nonneg hd ht'.le)]; linarith
  have h₆ := loss_change (y := d/s) h₅
    (by rw [abs_of_nonneg (div_nonneg hd hs'.le)]; linarith)
  have h₇ := mul_le_mul_of_nonneg_right (show s ≤ t by linarith)
    (loss_nonneg (h₅.trans (by norm_num)))
  refine ⟨h₂,(mul_le_mul_of_nonneg_left h₆ hs'.le).trans ?_⟩
  linarith only [h₇,mul_le_mul_of_nonneg_left h₄ speed_pos.le,
    mul_le_mul_of_nonneg_right speed_ten hm.le]

theorem Panels.edge (h : Panels Z m L E c ω) (a : Parameters Z m L E c)
    (hz : Z.domain = Finset.Icc l u)
    (hij : i ≤ j) (hj : j ≤ n) (hL : j ≤ i+L) (ht : span i j = 80*m)
    (hx : x ∈ Z.domain) (hy : y ∈ Z.domain) (hd : dist x y ≤ 30*m) :
    Connect Z ω i j x y (800*m) := by
  apply Connect.mono (a := speed*span i j)
  · apply clip_connect h.coherent (h.departure a) hz hij hj hx hy
    rw [span_eq hij] at ht
    exact (AccuratePair.iff.mp ((h.good i j hij hj hL x hx).accurate
      (by linarith [a.large]) y (by linarith [a.large]))).1
  rw [ht]
  linarith only [mul_le_mul_of_nonneg_right speed_ten (Nat.cast_nonneg (α := ℝ) m)]

theorem Parameters.cost (a : Parameters Z m L E c) (hs : s ≤ L) :
    s * ((E+40)/m) ≤ 1000*m := by
  have hm : 0 < (m:ℝ) := by linarith [a.large]
  rw [← mul_div_assoc,div_le_iff₀ hm]
  linarith only [a.budget,mul_le_mul_of_nonneg_right hs (by linarith [a.valid] : 0 ≤ E+40)]

theorem Panels.confined (h : Panels Z m L E c ω) (a : Parameters Z m L E c)
    (hz : Z.domain = Finset.Icc l u) (hw : l+↑(30*m:ℕ) ≤ u-↑(30*m:ℕ))
    (hij : i ≤ j) (hj : j ≤ n) (hL : j ≤ i+L)
    (hx : x ∈ Z.domain) (hy : y ∈ Z.domain)
    (ht : 10000*(m:ℝ) ≤ span i j) (hd : dist x y ≤ span i j/2) :
    Connect Z ω i j x y (shapeCost (j-i:ℕ) x y + 10000*m) := by
  let f := clip (l+↑(30*m:ℕ)) (u-↑(30*m:ℕ))
  have hf (z : ℤ) : f z ∈ inner l u m := clip_mem hw z
  have hf' (z : ℤ) : f z ∈ Z.domain := hz.symm ▸ inset_mem (hf z)
  have hc (z : ℤ) (hh : z ∈ Z.domain) : dist z (f z) ≤ 30*m := by
    simpa only [f,Nat.cast_mul,Nat.cast_ofNat] using
      inset_close (hz ▸ hh : z ∈ Finset.Icc l u) (30*m)
  let k := i+80*m
  let r := j-80*m
  have hbig : i+10000*m ≤ j := by
    rw [span] at ht
    exact_mod_cast (show (i:ℝ)+10000*m ≤ j by linarith)
  have h₁ : span i k = 80*m := by simp [span,k]
  have h₂ : span r j = 80*m := by
    rw [span,show r = j-80*m from rfl,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
    ring
  have h₃ : span k r = span i j-160*m := by unfold span at *; linarith
  have hm := a.large
  have hs : (m:ℝ) ≤ span k r := by linarith
  have hs' : 0 < span k r := by linarith
  have h₄ : span k r ≤ L := by
    have h₅ : (j:ℝ) ≤ i+L := by exact_mod_cast hL
    unfold span at *
    linarith
  obtain ⟨hv,hq⟩ := compressed_cost (m := m) (by linarith) ht h₃ (dist_nonneg _ _) hd
  have hp := h.edge a hz (show i ≤ k by omega) (by omega) (by omega) h₁ hx (hf' x) (hc x hx)
  have hp' := h.edge a hz (show r ≤ j by omega) hj (by omega) h₂ (hf' y) hy
    ((dist_symm _ _).le.trans (hc y hy))
  have hp'' := h.interpolate a hz (show k ≤ r by omega) (by omega) (by omega)
    hs (hf x) (hf y) (div_nonneg (dist_nonneg _ _) hs'.le) hv
    (by rw [div_mul_cancel₀ _ hs'.ne']; exact clip_contraction _ _ x y)
  apply ((hp.append hp'' (by omega) (by omega)).append hp' (by omega) (by omega)).mono
  rw [shape_dist,← span_eq hij]
  linarith only [a.cost h₄,hq,hm]

theorem Panels.uniform (h : Panels Z m L E c ω) (a : Parameters Z m L E c)
    (hz : Z.domain = Finset.Icc l u) (hw : l+↑(30*m:ℕ) ≤ u-↑(30*m:ℕ)) :
    Uniform Z L (10000*m) (c/100) ω := by
  intro i j hij hj hL
  apply h.estimates a hij hj hL
  exact fun _ hx _ hy => h.confined a hz hw hij hj hL hx hy

end
end KPZ.Barrier
