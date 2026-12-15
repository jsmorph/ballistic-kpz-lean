module

public import KPZ.ShortRows.Savings

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Response.Coordinates Response.Coordinates.Band
namespace Layout

variable {ι : Type} {A : Layout} {d : Data ι A.r A.D A.δ}
    {x t : A.Node d} {S : Set ℝ} {z : ι → Input} {g : ℝ} {U : ι → ℕ → ℝ}

private theorem short {m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) (hi : p ≤ m+1)
    (hb : 3*A.B*m ≤ (A.H+A.D)*A.Z + 5*A.F) :
    p*A.s ≤ A.e*A.r ∧ p*(2*A.D*A.W) + A.R*A.n ≤ A.e*A.W*A.n := by
  have hd : 0 < A.D+1 := by linarith [A.D_pos]
  have h₁ : A.B*p ≤ (A.H+A.D+1)*A.Z := by
    linarith only [mul_le_mul_of_nonneg_left hi A.B_pos.le,hb,A.high,A.B_pos,A.F_le,
      mul_nonneg A.B_pos.le hm]
  have h₂ : 100*(A.D+1)*p ≤ A.e*A.n := by
    apply le_of_mul_le_mul_left _ A.B_pos
    linarith! only [mul_le_mul_of_nonneg_left h₁ hd.le,A.large]
  have h₃ : p ≤ A.e*A.n := by linarith only [h₂,hp,mul_nonneg A.D_pos.le hp]
  have h₄ : p*(2*A.D) ≤ A.e*A.n/2 := by
    linarith only [h₂,hp,mul_nonneg A.D_pos.le hp]
  exact ⟨by linarith! only [mul_le_mul_of_nonneg_right h₃ A.s_pos.le,
    mul_le_mul_of_nonneg_left A.span A.tolerance.le],
    by linarith! only [mul_le_mul_of_nonneg_right h₄ A.W_pos.le,
      mul_le_mul_of_nonneg_right A.small A.n_pos.le,mul_pos A.close A.n_pos]⟩

theorem arc.located (h : arc S z x t g) (hz : ∀ i, Coarse.Sound S (z i))
    (hl : A.Links d S z) (hu : ∀ i, A.Follows d S (z i) i (U i))
    (hg : (A.saving-A.H)*A.Z ≤ g) :
    Located d A.u (A.cut A.K) A.saving A.e x.pt.time t.pt.time x.pt.site t.pt.site g := by
  have he := h.gain hz hl hu
  let m := A.n - (t.panel:ℝ) - 1 + x.panel
  have hx : 0 ≤ (x.panel:ℝ) := Nat.cast_nonneg _
  have ht : (t.panel:ℝ)+1 ≤ A.n := by
    simpa using (show ((t.panel+1:ℕ):ℝ) ≤ A.n from Nat.cast_le.mpr t.valid)
  have hm : 0 ≤ m := by unfold m; linarith
  have hf := mul_le_mul_of_nonneg_right (A.rate_lower d x.label) hm
  have hb : 3*A.B*m ≤ (A.H+A.D)*A.Z + 5*A.F := by
    unfold m at hf ⊢
    have hi := (neg_le_abs _).trans (d.offset_le x.label)
    linarith only [hf,he,hg,A.rate_total d x.label,mul_le_mul_of_nonneg_right hi A.Z_pos.le]
  have h₁ := short (A := A) hm (show 0 ≤ (x.panel:ℝ)+1 by linarith)
    (by unfold m; linarith) hb
  have h₂ := short (A := A) hm (show 0 ≤ A.n-(t.panel:ℝ) by linarith)
    (by unfold m; linarith) hb
  refine ⟨x.label,?_,?_,?_,?_,?_⟩
  · have hx' := x.ends
    rw [cut_add,cut,row] at hx'
    linarith only [hx',h₁.1]
  · have ht' := t.begins
    rw [cut,row] at ht' ⊢
    linarith! only [ht',h₂.1]
  · have hstep := A.line_diff d x.label (Nat.zero_le x.panel)
    rw [pos_zero,Nat.cast_zero] at hstep
    refine (abs_sub_le _ (A.pos d x.label x.panel) _).trans ?_
    apply le_of_mul_le_mul_right _ A.n_pos
    linarith only [hstep,h₁.2,mul_le_mul_of_nonneg_right x.near A.n_pos.le,
      mul_pos A.D_pos A.W_pos]
  · have hstep := A.line_diff d t.label t.valid.le
    rw [pos_last,abs_sub_comm] at hstep
    rw [h.1]
    refine (abs_sub_le _ (A.pos d t.label t.panel) _).trans ?_
    apply le_of_mul_le_mul_right _ A.n_pos
    linarith! only [hstep,h₂.2,mul_le_mul_of_nonneg_right t.near A.n_pos.le]
  · unfold m at hf
    linarith! only [he,hf,mul_nonneg A.B_pos.le hm,A.rate_total d x.label,A.error,A.F_pos]

theorem locate (h : Chain (arc S z) toll x t g) (hz : ∀ i, Coarse.Sound S (z i))
    (hl : A.Links d S z) (hu : ∀ i, A.Follows d S (z i) i (U i))
    (hg : (A.saving-A.H)*A.Z ≤ g) :
    Located d A.u (A.cut A.K) A.saving A.e x.pt.time t.pt.time x.pt.site t.pt.site g := by
  have hp : 0 ≤ (A.D+2)*A.Z := mul_nonneg (by linarith [A.D_pos]) A.Z_pos.le
  have hn : 0 ≤ (A.H+1)*A.Z := mul_nonneg (by linarith [A.H_pos]) A.Z_pos.le
  rcases (h.price (P := valueAt) hp hn (fun _ _ _ h => h.price hz hl hu)
    (fun _ _ _ h => h)).2 with hh|hh
  · exact hh.located hz hl hu hg
  have hs : A.saving*A.Z = 4*A.B*A.n := div_mul_cancel₀ _ A.Z_pos.ne'
  have hi : (t.panel:ℝ) ≤ A.n := Nat.cast_le.mpr t.valid.le
  unfold valueAt at hh
  exfalso
  linarith only [hg,hh,hs,mul_le_mul_of_nonneg_left hi A.B_pos.le,
    mul_nonneg A.B_pos.le (Nat.cast_nonneg (α := ℝ) x.panel),A.Z_pos]

end Layout

end
end KPZ.ShortRows
