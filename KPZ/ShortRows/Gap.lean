module

public import KPZ.ShortRows.Lines

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Response.Coordinates Response.Coordinates.Band
namespace Layout

variable {ι : Type} (A : Layout)

/-- The old gains on fragments of consecutive panels, priced at one fixed
spatial slope.  The bound applies even when the other endpoint is unbounded. -/
def Control (S : Set ℝ) (y : Input) :=
  ∀ ⦃j k : ℕ⦄, j ≤ k → k ≤ A.K → ∀ ⦃a b w⦄, Walk S y a b w →
    A.cut j ≤ a.time → b.time ≤ A.cut k → a.site ∈ A.box ∨ b.site ∈ A.box →
    earned a.time b.time w + A.q*|(b.site:ℝ)-a.site| ≤ A.L*((k:ℝ)-j)

def Preserves (S : Set ℝ) (y z : Input) :=
  ∀ ⦃a b g⦄, A.cut 0 ≤ a.time → b.time ≤ A.cut A.K →
    Reach S A.box y a b g → Reach S A.box z a b g

variable {A} {d : Data ι A.r A.D A.δ}

def arc (S : Set ℝ) (z : ι → Input) (x y : A.Node d) (g : ℝ) :=
  x.label = y.label ∧ Reach S A.box (z x.label) x.pt y.pt g

def valueAt (x : A.Node d) := 4*A.B*x.panel

def toll (x y : A.Node d) (g : ℝ) :=
  g ≤ valueAt y - valueAt x - (2*((A.D+2)*A.Z)+(A.H+1)*A.Z)

variable {S : Set ℝ} {y z : Input} {x t : A.Node d} {w : List Move}

theorem Node.begins (x : A.Node d) : A.cut x.panel ≤ x.pt.time :=
  (A.begins x.panel).le.trans x.first

theorem Node.ends (x : A.Node d) : x.pt.time ≤ A.cut (x.panel+1) :=
  x.last.trans (A.ends x.panel).le

theorem Node.left (x : A.Node d) : A.cut 0 ≤ x.pt.time :=
  (A.cut_mono (Nat.zero_le _)).trans x.begins

theorem Node.right (x : A.Node d) : x.pt.time ≤ A.cut A.K :=
  x.ends.trans (A.cut_mono x.valid)

private theorem pay {g : ℝ} (h : x.panel ≤ t.panel)
    (hh : g + A.δ*A.q*A.W ≤ 3*A.L*((t.panel:ℝ)-x.panel+2)) : toll x t g := by
  have hc : (x.panel:ℝ) ≤ t.panel := Nat.cast_le.mpr h
  have hp := mul_nonneg (show 0 ≤ 4*A.B-3*A.L by linarith [A.low,A.loss])
    (sub_nonneg.mpr hc)
  unfold toll valueAt
  linarith! only [hp,hh,A.penalty,A.high,A.low,A.loss,A.F_le,
    mul_pos A.D_pos A.Z_pos,mul_pos A.H_pos A.Z_pos,A.Z_pos]

theorem Control.switch (h : A.Control S y) (hw : Walk S y x.pt t.pt w)
    (hl : x.label ≠ t.label) : toll x t (earned x.pt.time t.pt.time w) := by
  have hi := Node.order hw.order
  have hc := h (Nat.le_succ_of_le hi) t.valid hw x.begins t.ends (.inl x.mem)
  push_cast at hc
  apply pay hi
  have hp := mul_le_mul_of_nonneg_left (Node.different hw.order hl) A.price.le
  have he : 0 ≤ (t.panel:ℝ)-x.panel := sub_nonneg.mpr (Nat.cast_le.mpr hi)
  linarith only [hc,hp,A.loss,mul_nonneg A.loss.le he,
    mul_le_mul_of_nonneg_left A.cheap (show 0 ≤ (t.panel:ℝ)-x.panel+2 by linarith)]

theorem Control.exit (h : A.Control S y) (hy : Coarse.Sound S y)
    (hw : Walk S y x.pt t.pt w) (ho : ¬ inside A.box x.pt.site w) :
    toll x t (earned x.pt.time t.pt.time w) := by
  have hi := Node.order hw.order
  apply pay hi
  have hex : ∃ i, visits x.pt.site w i ∧ i ∉ A.box := by
    by_contra! hn
    exact ho (inside.of_visits hn)
  obtain ⟨i,⟨p,q,rfl,rfl⟩,he⟩ := hex
  obtain ⟨b,hp,hq⟩ := hw.cut hy
  rw [hp.stop,A.mem_box] at he
  have h₁ := h (Nat.le_succ_of_le hi) t.valid hp x.begins (hq.order.trans t.ends) (.inl x.mem)
  have h₂ := h (Nat.le_succ_of_le hi) t.valid hq (x.begins.trans hp.order) t.ends (.inr t.mem)
  push_cast at h₁ h₂
  have hd : A.W ≤ |(b.site:ℝ)-x.pt.site| + A.R := by
    linarith only [he,x.bounded,abs_sub_abs_le_abs_sub (b.site:ℝ) x.pt.site]
  have hk := mul_le_mul_of_nonneg_left hd A.price.le
  have h₃ := mul_le_mul_of_nonneg_right A.gap (mul_pos A.price A.W_pos).le
  have hn : 0 ≤ (t.panel:ℝ)-x.panel := sub_nonneg.mpr (Nat.cast_le.mpr hi)
  rw [earned_append _ b.time]
  linarith only [h₁,h₂,hk,h₃,A.cheap,A.loss,mul_nonneg A.loss.le hn,
    mul_nonneg A.price.le (abs_nonneg ((t.pt.site:ℝ)-b.site))]

theorem Control.bridge {f : ι → Input} (h : A.Control S y) (hy : Coarse.Sound S y)
    (hf : ∀ i, Coarse.Sound S (f i)) (hp : ∀ i, A.Preserves S y (f i)) :
    Bridge S y z (Node.pt (A := A) (d := d)) (arc S f) toll := by
  intro x t w hw
  by_cases he : x.label = t.label
  swap
  · exact Or.inl (h.switch hw.1 he)
  by_cases hi : inside A.box x.pt.site w
  swap
  · exact Or.inl (h.exit hy hw.1 hi)
  right
  intro a b g k ha hb
  obtain ⟨ha,h₁⟩ := ha
  obtain ⟨hb,h₂⟩ := hb
  have hl := ha.trans he
  rw [← hl] at h₂
  have ht := hp a.label x.left t.right
    (show Reach S A.box y x.pt t.pt (earned x.pt.time t.pt.time w) from
      ⟨w,hw.1,hi,le_rfl⟩)
  exact ⟨hl.trans hb,(h₁.concat ht (hf _)).concat h₂ (hf _)⟩

end Layout

end
end KPZ.ShortRows
