module

public import KPZ.ShortRows.Gap

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Response.Coordinates Response.Coordinates.Band
namespace Layout

variable {ι : Type} (A : Layout) (d : Data ι A.r A.D A.δ)

def rate (i : ι) := 4*A.B - d.offset i*A.Z/A.n

theorem offset_small (i : ι) : |d.offset i*A.Z/A.n| ≤ A.B := by
  rw [abs_div,abs_mul,abs_of_pos A.n_pos,abs_of_pos A.Z_pos,div_le_iff₀ A.n_pos]
  apply (mul_le_mul_of_nonneg_right (d.offset_le i) A.Z_pos.le).trans
  exact (mul_le_mul_of_nonneg_right (by linarith [A.H_pos]) A.Z_pos.le).trans A.big

theorem rate_lower (i : ι) : 3*A.B ≤ A.rate d i := by
  unfold rate
  linarith only [(abs_le.mp (A.offset_small d i)).2]

theorem rate_upper (i : ι) : A.rate d i ≤ 5*A.B := by
  unfold rate
  linarith only [(abs_le.mp (A.offset_small d i)).1]

theorem rate_pos (i : ι) : 0 < A.rate d i := by linarith [A.rate_lower d i,A.B_pos]

theorem rate_total (i : ι) : A.rate d i*A.n = (A.saving-d.offset i)*A.Z := by
  rw [rate,saving,sub_mul,sub_mul,div_mul_cancel₀ _ A.n_pos.ne',
    div_mul_cancel₀ _ A.Z_pos.ne']

structure Follows (S : Set ℝ) (z : Input) (i : ι) (U : ℕ → ℝ) : Prop where
  score : ∀ j ≤ A.K, Best S A.box z (A.endPt d i 0) (A.endPt d i j) (U j)
  close : ∀ j ≤ A.K, |U j - A.rate d i*j| ≤ 2*A.F

def Links (S : Set ℝ) (z : ι → Input) :=
  ∀ x : A.Node d, x.pt.time ∈ S →
    Reach S A.box (z x.label) (A.endPt d x.label x.panel) x.pt (-A.L) ∧
    Reach S A.box (z x.label) x.pt (A.endPt d x.label (x.panel+1)) (-A.L)

variable {A d} {x t : A.Node d} {S : Set ℝ} {z : ι → Input} {g : ℝ} {U : ι → ℕ → ℝ}

theorem arc.gain (h : arc S z x t g) (hz : ∀ i, Coarse.Sound S (z i))
    (hl : A.Links d S z) (hu : ∀ i, A.Follows d S (z i) i (U i)) :
    g ≤ A.rate d x.label*((t.panel:ℝ)+1-x.panel) + 5*A.F := by
  obtain ⟨he,hg⟩ := h
  have hf := hu x.label
  have hs := hz x.label
  have hpt := hg.choose_spec.1
  have hr := (hl t hpt.right).2
  rw [← he] at hr
  have h₁ := (hf.score x.panel x.valid.le).reach
  have h₂ := (((h₁.concat (hl x hpt.left).1 hs).concat hg hs).concat hr hs)
  have h₃ := (hf.score _ t.valid).bound h₂
  have h₄ := (abs_le.mp (hf.close x.panel x.valid.le)).1
  have h₅ := (abs_le.mp (hf.close _ t.valid)).2
  push_cast at h₅
  linarith only [h₃,h₄,h₅,A.loss,A.low,A.high]

theorem arc.price (h : arc S z x t g) (hz : ∀ i, Coarse.Sound S (z i))
    (hl : A.Links d S z) (hu : ∀ i, A.Follows d S (z i) i (U i)) :
    g ≤ valueAt t - valueAt x + (A.D+2)*A.Z := by
  obtain ⟨_,hw,_⟩ := h.2
  have hm : 0 ≤ (t.panel:ℝ)+1-x.panel := by
    linarith [show (x.panel:ℝ) ≤ t.panel from Nat.cast_le.mpr (Node.order hw.order)]
  have hn : (t.panel:ℝ)+1-x.panel ≤ A.n := by
    have ht : ((t.panel+1:ℕ):ℝ) ≤ A.n := Nat.cast_le.mpr t.valid
    push_cast at ht
    linarith [Nat.cast_nonneg (α := ℝ) x.panel]
  have he : A.rate d x.label - 4*A.B ≤ A.D*A.Z/A.n := by
    rw [rate,sub_right_comm,sub_self,zero_sub,← neg_div,div_le_div_iff_of_pos_right A.n_pos,
      ← neg_mul]
    exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (d.offset_le _)) A.Z_pos.le
  have hp := (mul_le_mul_of_nonneg_right he hm).trans
    (mul_le_mul_of_nonneg_left hn (div_nonneg (mul_pos A.D_pos A.Z_pos).le A.n_pos.le))
  rw [div_mul_cancel₀ _ A.n_pos.ne'] at hp
  unfold valueAt
  linarith only [h.gain hz hl hu,hp,A.high,A.B_pos,A.F_le]

end Layout

end
end KPZ.ShortRows
