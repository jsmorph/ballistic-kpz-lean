module

public import KPZ.Sharp.Transit.Span

@[expose] public section

namespace KPZ.Sharp.Transit

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Packing Output

variable {g : Grid} {c : Setup} {s : Bool} {u : Fin g.rows} {i j k : ℤ}
  {v w : Vertex} {ω η : Inputs} {a : Point} {l : Label c.f}
  {A B : ℝ}

def primary (hg : FrameAt g c) (u : Fin g.rows) :
    Choice.Primary g c (Choice.center u) costBound where
  frame := hg
  center := (center_bounds u).trans (by norm_num)
  m := observed hg u false
  point := observed_measurable _ _ _
  uses := (observed_uses _ _ _).mono (box_mono c.drift.le (by decide))
  value := observed_regular _ _ _
  near ω := by
    rw [observed_point,← height_false]
    exact (station_time _ _ _ _).trans (by linarith [g.s_le])
  Y := chargeBound c u false
  ordinary := observed_spend hg u false
  nonneg _ := ordinary_nonneg _ _ _ _
  small := chargeBound_small _ _ _
  localize := (chargeBound_uses hg _ _).mono (box_mono c.drift.le (by decide))

def slopeCost : ℝ := 200000001

def estimate (c : Setup) (u : Fin g.rows) (A B : ℝ) (ω : Inputs) :=
  edge g c 0 u A B (viewAt c u false ω) + g.s + arms c g (viewAt c u false ω)

theorem estimate_low (ha : 0 ≤ A) (hb : 0 ≤ B) (c : Setup) (u : Fin g.rows) (ω : Inputs) :
    -B ≤ estimate c u A B ω :=
  le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (edge_lower ha hb _ _ _ _ _) g.s_pos.le)
    (arms_nonneg _ _ _)

theorem estimate_upper (ha : 0 ≤ A) (hb : 0 ≤ B) (c : Setup) (u : Fin g.rows) :
    Choice.Upper c.Λ (estimate c u A B)
      ((∫ ω, edge g c 0 u A B ω ∂inputs c.Λ)+slopeCost*g.s) := by
  have hs := viewAt_law c u false
  have hm := edge_measurable g c 0 u A B
  have hi := edge_integrable ha hb g c 0 u
  have he : Choice.Upper c.Λ (fun ω => edge g c 0 u A B (viewAt c u false ω))
      (∫ ω, edge g c 0 u A B ω ∂inputs c.Λ) :=
    ⟨⟨hm.comp hs.measurable,hs.integrable_comp_of_integrable hi⟩,(integral_preserving hs hm).le⟩
  have hw := sample_small (arms_small c g) g (height u false) false
  apply ((he.add (Choice.upper_const _ g.s)).add (Choice.upper_small hw)).mono
  unfold slopeCost
  exact le_of_eq (by ring)

theorem estimate_usual (hg : FrameAt g c) (u : Fin g.rows) (ω : Inputs) (B : ℝ)
    (h : (primary hg u).Y ω ≤ A) :
    Spend g c (Choice.center u) ω (observed hg u false ω)
      (slotMark c (observed hg u false) 1 ω) (estimate c u A B ω) := by
  by_cases ht : A ≤ edge g c 0 u A B (viewAt c u false ω)+g.s
  · exact (primary hg u).ordinary ω |>.mono
      (le_add_of_le_of_nonneg (h.trans ht) (arms_nonneg _ _ _))
  rw [observed_shift]
  exact (linked hg u (lt_add_of_pos_right _ g.s_pos) (le_of_not_ge ht)).spend (by norm_num)

end
end KPZ.Sharp.Transit
