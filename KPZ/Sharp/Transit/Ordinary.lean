module

public import KPZ.Sharp.Transit.Labels
public import KPZ.Sharp.Transit.Exact

@[expose] public section

namespace KPZ.Sharp.Transit

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Packing Output

variable {g : Grid} {c : Setup} {s : Bool} {u : Fin g.rows} {i j k : ℤ}
  {v w : Vertex} {ω η : Inputs} {a : Point} {l : Label c.f}

theorem small_mul {Λ : ℕ} {F : Inputs → ℝ} {K r : ℝ} (h : Small Λ F K) (hr : 0 ≤ r) :
    Small Λ (fun ω => r*F ω) (r*K) := by
  refine ⟨⟨measurable_const.mul h.meas,h.int.const_mul _⟩,?_⟩
  simp_rw [abs_mul,abs_of_nonneg hr,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.bound hr

theorem raw_time (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) (i : ℤ) :
    |time c (slotMark c (raw hg u s) i ω).point-(i+height u s)| ≤ g.s/500 :=
  shifted_time hg u s ω i

theorem raw_through (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) (i : ℤ) :
    Through ((road c u s).site ω) (slotMark c (raw hg u s) i ω).point :=
  shifted_through hg u s ω i

theorem raw_wall (hg : FrameAt g c) (u : Fin g.rows) (ω : Inputs) (i : ℤ) :
    OnWall c i ω (slotMark c (raw hg u false) i ω).point := shifted_wall hg u ω i

theorem raw_on_wall (hg : FrameAt g c) (u : Fin g.rows) (ω : Inputs) (i : ℤ) :
    slotMark c (raw hg u false) i ω =
      labelAt c i (slotMark c (raw hg u false) i ω).point ω :=
  shifted_label c ω _ i

theorem raw_window (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs)
    (hi : |i| ≤ 100) : InWindow c.f (start c u s) 200 (slotMark c (raw hg u s) i ω).point := by
  apply window_of_time
  have h₁ : |(i:ℝ)| ≤ 100 := by exact_mod_cast hi
  rw [start_time hg,abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp (raw_time hg u s ω i),g.s_le]

theorem raw_in_wall (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) (i : ℤ) :
    InWindow c.f (slot c i) 200 (slotMark c (raw hg u s) i ω).point := by
  apply window_of_time
  rw [slot_origin,abs_le]
  constructor <;> linarith only [abs_le.mp (raw_time hg u s ω i),abs_le.mp (height_le u s),g.s_le]

theorem raw_switch (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs)
    (hi : |i| ≤ 100) :
    |(stamp c (c.label false) (start c u s) (slotMark c (raw hg u s) i ω).point ω).value -
      (slotMark c (raw hg u s) i ω).value| ≤
        switch c (c.label false) (start c u s) (c.label true) (slot c i) ω := by
  cases s
  · nth_rw 2 [raw_on_wall hg u ω i]
    exact stamp_switch (l := c.label false) (a := start c u false)
      (e := c.label true) (d := slot c i) (raw_through hg u false ω i) (raw_wall hg u ω i)
      (raw_window hg u false ω hi) (raw_in_wall hg u false ω i)
  have he : slotMark c (raw hg u true) i ω =
      stamp c (c.label false) (start c u true) (slotMark c (raw hg u true) i ω).point ω :=
    stamp_slot (l := c.label false) rfl _ _ _ _
  rw [← he,sub_self,abs_zero]
  exact switch_nonneg _ _ _ _ _ _

def costBound : ℝ := 500000000000

def ordinary (c : Setup) (u : Fin g.rows) (s : Bool) (ω : Inputs) :=
  2*rate c (c.label false) (start c u s) ω +
    switch c (c.label false) (start c u s) (c.label true) (slot c 0) ω +
    switch c (c.label false) (start c u s) (c.label true) (slot c 1) ω

theorem ordinary_nonneg (c : Setup) (u : Fin g.rows) (s : Bool) (ω : Inputs) :
    0 ≤ ordinary c u s ω :=
  add_nonneg (add_nonneg (mul_nonneg (by norm_num) (rate_nonneg _ _ _ _))
    (switch_nonneg _ _ _ _ _ _)) (switch_nonneg _ _ _ _ _ _)

theorem ordinary_small (c : Setup) (u : Fin g.rows) (s : Bool) :
    Small c.Λ (ordinary c u s) costBound := by
  have h (s : Bool) : (c.label s).road.mean c.Λ ≤ c.β := c.mean
  apply ((small_mul (rate_small (h false) (start c u s))
    (by norm_num : (0:ℝ) ≤ 2)).add
    (switch_small (h false) (h true) _ _ ) |>.add
    (switch_small (h false) (h true) _ _)).mono
  norm_num [costBound]

theorem ordinary_uses (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) :
    Uses (box c.f 0 407) (ordinary c u s) := by
  have ha := box_mono c.drift.le (by decide : 2 ≤ 100) (start_near hg u s)
  intro ω η he
  rw [ordinary,ordinary,rate_uses ha _ ω η he,switch_uses ha _ _ _ ω η he,
    switch_uses ha _ _ _ ω η he]

theorem ordinary_run (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) :
    ∃ q p, c.Follows ω (raw hg u s ω) (slotMark c (raw hg u s) 1 ω) q p ∧
      |q| ≤ ordinary c u s ω ∧
      ∀ z ∈ (raw hg u s ω).point::p, Through ((road c u s).site ω) z := by
  have h := abs_le.mp (raw_time hg u s ω 1)
  rw [Int.cast_one] at h
  have h₀ := abs_le.mp (raw_time hg u s ω 0)
  rw [Int.cast_zero,slotMark_zero] at h₀
  have hv := raw_through hg u s ω 0
  have hw := raw_window hg u s ω (i := 0) (by decide)
  have hs := raw_switch hg u s ω (i := 0) (by decide)
  rw [slotMark_zero] at hv hw hs
  obtain ⟨q,p,hp,hq,ht⟩ := run_relabeled (l := c.label false) (a := start c u s)
    hv (raw_through hg u s ω 1) (by linarith only [h,h₀,g.s_le]) hw
    (raw_window hg u s ω (i := 1) (by decide)) hs (raw_switch hg u s ω (i := 1) (by decide))
  exact ⟨q,p,hp,hq.trans (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_right (by linarith only [h,h₀,g.s_le]) (rate_nonneg _ _ _ _))
    _) _),ht⟩

end
end KPZ.Sharp.Transit
