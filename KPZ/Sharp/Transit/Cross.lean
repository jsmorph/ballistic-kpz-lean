module

public import KPZ.Sharp.Transit.Gates

@[expose] public section

namespace KPZ.Sharp.Transit

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Packing Output

variable {g : Grid} {c : Setup} {s : Bool} {u : Fin g.rows} {i j k : ℤ}
  {v w : Vertex} {ω η : Inputs} {a : Point} {l : Label c.f}
  {A B H x : ℝ}

def Prepared (c : Setup) (u : Fin g.rows) (s : Bool) (i : ℤ) (x : ℝ)
    (ω : Inputs) (v : Vertex) := AtWall c u 12 i ω v ∧
  time c v ≤ i+Choice.center u+ramp g s i+x*g.s

theorem ready (h : GatePoint c u s 1 ω v) : Prepared c u s 1 (1/4) ω v := by
  refine ⟨h.at_wall,?_⟩
  linarith only [abs_le.mp h.near,ramp_start u s,g.s_pos]

theorem precedes (h : Prepared c u s 63 (-1/4) ω v)
    (k : GatePoint c u (!s) 63 ω w) : time c v ≤ time c w := by
  linarith only [h.2,abs_le.mp k.near,ramp_end u s,g.s_pos]

theorem Prepared.weaken (h : Prepared c u s i (-1/4) ω v) :
    Prepared c u s i (1/4) ω v :=
  ⟨h.1,by linarith only [h.2,g.s_pos]⟩

theorem arm_price (hg : FrameAt g c) (hv : AtWall c u 12 i ω v) (hw : AtWall c u 12 i ω w)
    (ht : time c v ≤ time c w) (hh : wallRate c i ω ≤ H) :
    Spend g c (Choice.center u) ω (labelAt c i v ω) (labelAt c i w ω) H := by
  refine ((arm hg (by norm_num) hv hw ht).direct (by norm_num)).mono ?_
  exact (mul_le_of_le_one_left (wallRate_nonneg _ _ _) (by linarith [g.s_le])).trans hh

theorem extend (hg : FrameAt g c) (h : Clear c u s A B H ω)
    (hi : 1 ≤ i) (hi' : i ≤ 62) (hv : Prepared c u s i (1/4) ω v) :
    ∃ w, Prepared c u s (i+1) (-1/4) ω w ∧ Spend g c (Choice.center u) ω
      (labelAt c i v ω) (labelAt c (i+1) w ω) (2*H) := by
  obtain ⟨a,w,hs⟩ := span hg (level_aligned u s i) (ramp_range g s hi hi') (h.link hi hi') h.upper
  have he : time c v ≤ time c a := by
    linarith only [hv.2,abs_le.mp hs.begin_time,g.s_pos]
  refine ⟨w,⟨hs.right,?_⟩,?_⟩
  · rw [Int.cast_add,Int.cast_one]
    linarith only [abs_le.mp hs.end_time,ramp_step g s i,g.s_pos]
  rw [two_mul]
  exact (arm_price hg hv.1 hs.left he (h.wall hi (by omega))).append
    (hs.paid.direct (by norm_num))

theorem cross_prefix (hg : FrameAt g c) (h : Clear c u s A B H ω) (n : ℕ) (hn : n ≤ 61) :
    ∃ v, Prepared c u s (n+1) (1/4) ω v ∧ Spend g c (Choice.center u) ω
      (issued hg u s ω) (labelAt c (n+1) v ω) ((1+2*n)*H) := by
  induction n with
  | zero =>
    obtain ⟨v,hv⟩ := gate_exists hg u s ω 1
    simp only [Nat.cast_zero,zero_add,mul_zero,add_zero,one_mul]
    exact ⟨v,ready hv,(enter hg hv).mono h.gates.1⟩
  | succ n ih =>
    obtain ⟨v,hv,hq⟩ := ih (by omega)
    obtain ⟨w,hw,ht⟩ := extend hg h (i := n+1) (by omega) (by omega) hv
    rw [Nat.cast_succ,Nat.cast_succ]
    exact ⟨w,hw.weaken,(hq.append ht).mono (le_of_eq (by ring))⟩

theorem cross (hg : FrameAt g c) (h : Clear c u s A B H ω) :
    Spend g c (Choice.center u) ω (issued hg u s ω)
      (slotMark c (issued hg u (!s)) 64 ω) (127*H) := by
  obtain ⟨v,hv,hq⟩ := cross_prefix hg h 61 le_rfl
  norm_num only [Nat.cast_ofNat,show (61:ℤ)+1 = 62 by rfl] at hv hq
  obtain ⟨w,hw,hr⟩ := extend hg h (i := 62) (by decide) (by decide) hv
  obtain ⟨z,hz⟩ := gate_exists hg u (!s) ω 63
  have ha := arm_price hg hw.1 hz.at_wall (precedes hw hz) (h.wall (by decide) (by decide))
  have hb := (leave hg hz).mono h.gates.2
  exact (((hq.append hr).append ha).append hb).mono (le_of_eq (by ring))

end
end KPZ.Sharp.Transit
