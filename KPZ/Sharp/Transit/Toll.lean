module

public import KPZ.Sharp.Transit.Ramp

@[expose] public section

namespace KPZ.Sharp.Transit

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Packing Output

variable {g : Grid} {c : Setup} {s : Bool} {u : Fin g.rows} {i j k : ℤ}
  {v w : Vertex} {ω η : Inputs} {a : Point} {l : Label c.f}
  {A B H : ℝ}

def gate (c : Setup) (u : Fin g.rows) (s : Bool) (i : ℤ) (ω : Inputs) :=
  2*rate c (auxiliary g c s) (start c u s) ω +
  switch c (auxiliary g c s) (start c u s) (c.label true) (slot c i) ω

def gaps (c : Setup) (u : Fin g.rows) (s : Bool) (A B : ℝ) (ω : Inputs) :=
  ∑ i ∈ Finset.Icc (1:ℤ) 62, positiveEdge g c i (level u s i) A B ω

def sides (c : Setup) (ω : Inputs) := ∑ i ∈ Finset.Icc (1:ℤ) 63, wallRate c i ω

def toll (c : Setup) (u : Fin g.rows) (s : Bool) (A B : ℝ) (ω : Inputs) :=
  gaps c u s A B ω+sides c ω+gate c u s 1 ω+gate c u (!s) 63 ω

def tollBound (g : Grid) :=
  (Finset.Icc (1:ℤ) 62).card*(g.rows*2000000001:ℝ) +
  (Finset.Icc (1:ℤ) 63).card*(50000000:ℝ) + costBound + costBound

theorem gate_nonneg (c : Setup) (u : Fin g.rows) (s : Bool) (i : ℤ) (ω : Inputs) :
    0 ≤ gate c u s i ω :=
  add_nonneg (mul_nonneg (by norm_num) (rate_nonneg _ _ _ _)) (switch_nonneg _ _ _ _ _ _)

theorem gate_small (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (i : ℤ) :
    Small c.Λ (gate c u s i) costBound := by
  have hm := auxiliary_mean hg s
  apply ((small_mul (rate_small hm (start c u s)) (by norm_num : (0:ℝ) ≤ 2)).add
    (switch_small (e := c.label true) hm c.mean _ _)).mono
  norm_num [costBound]

theorem gate_uses (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (i : ℤ) :
    Uses (box c.f 0 407) (gate c u s i) := by
  intro ω η he
  have ha := box_mono c.drift.le (by decide : 2 ≤ 100) (start_near hg u s)
  rw [gate,gate,rate_uses ha _ ω η he,switch_uses ha _ _ _ ω η he]

theorem gaps_nonneg (c : Setup) (u : Fin g.rows) (s : Bool) (A B : ℝ) (ω : Inputs) :
    0 ≤ gaps c u s A B ω := Finset.sum_nonneg (fun _ _ => le_max_left _ _)

theorem sides_nonneg (c : Setup) (ω : Inputs) : 0 ≤ sides c ω :=
  Finset.sum_nonneg (fun _ _ => wallRate_nonneg _ _ _)

theorem toll_nonneg (c : Setup) (u : Fin g.rows) (s : Bool) (A B : ℝ) (ω : Inputs) :
    0 ≤ toll c u s A B ω :=
  add_nonneg (add_nonneg (add_nonneg (gaps_nonneg _ _ _ _ _ _) (sides_nonneg _ _))
    (gate_nonneg _ _ _ _ _)) (gate_nonneg _ _ _ _ _)

theorem toll_small (hg : FrameAt g c) (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : mean g c A B ≤ 1)
    (u : Fin g.rows) (s : Bool) :
    Small c.Λ (toll c u s A B) (tollBound g) := by
  have hgaps := Small.sum (Finset.Icc (1:ℤ) 62)
    (fun i => positiveEdge g c i (level u s i) A B)
    (fun _ _ => positiveEdge_small hg ha hb hm _ _)
  have hw := Small.sum (Finset.Icc (1:ℤ) 63) (wallRate c) (fun _ _ => wallRate_small _ _)
  exact ((hgaps.add hw).add (gate_small hg u s 1)).add (gate_small hg u (!s) 63)

theorem toll_uses (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (A B : ℝ) :
    Uses (box c.f 0 407) (toll c u s A B) := by
  intro ω η he
  have hx : gaps c u s A B ω = gaps c u s A B η := by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    exact level_uses hg u s A B hl hu ω η he
  have hy : sides c ω = sides c η := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact wallRate_uses c (by rw [abs_le]; omega) ω η he
  rw [toll,toll,hx,hy,gate_uses hg u s _ ω η he,gate_uses hg u (!s) _ ω η he]

def Clear (c : Setup) (u : Fin g.rows) (s : Bool) (A B H : ℝ) (ω : Inputs) : Prop :=
  H ≤ A ∧ toll c u s A B ω < H

namespace Clear

variable (h : Clear c u s A B H ω)
include h

theorem upper : H ≤ A := h.1

theorem below : toll c u s A B ω < H := h.2

theorem nonneg : 0 ≤ H := (toll_nonneg _ _ _ _ _ _).trans h.below.le

theorem gates : gate c u s 1 ω ≤ H ∧ gate c u (!s) 63 ω ≤ H := by
  have he := h.below
  unfold toll at he
  constructor <;> linarith only [he,gaps_nonneg c u s A B ω,sides_nonneg c ω,
    gate_nonneg c u s 1 ω,gate_nonneg c u (!s) 63 ω]

theorem link (hi : 1 ≤ i) (hi' : i ≤ 62) :
    edge g c i (level u s i) A B ω < H := by
  have hh : positiveEdge g c i (level u s i) A B ω ≤ gaps c u s A B ω :=
    Finset.single_le_sum (f := fun i => positiveEdge g c i (level u s i) A B ω)
      (fun _ _ => le_max_left _ _) (Finset.mem_Icc.mpr ⟨hi,hi'⟩)
  have he := h.below
  unfold toll at he
  exact (le_max_right (0:ℝ) _).trans_lt (hh.trans_lt (by
    linarith only [he,sides_nonneg c ω,gate_nonneg c u s 1 ω,gate_nonneg c u (!s) 63 ω]))

theorem wall (hi : 1 ≤ i) (hi' : i ≤ 63) : wallRate c i ω ≤ H := by
  have hh : wallRate c i ω ≤ sides c ω :=
    Finset.single_le_sum (f := fun i => wallRate c i ω)
      (fun _ _ => wallRate_nonneg _ _ _) (Finset.mem_Icc.mpr ⟨hi,hi'⟩)
  have he := h.below
  unfold toll at he
  linarith only [he,hh,gaps_nonneg c u s A B ω,gate_nonneg c u s 1 ω,gate_nonneg c u (!s) 63 ω]

end Clear

end
end KPZ.Sharp.Transit
