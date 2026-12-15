module

public import KPZ.Sharp.Transit.Location

@[expose] public section

namespace KPZ.Sharp.Transit

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Packing Output

variable {g : Grid} {c : Setup} {s : Bool} {u : Fin g.rows} {i j k : ℤ}
  {v w : Vertex} {ω η : Inputs} {a : Point} {l : Label c.f}
  {d : Point} {e : Label c.f}

def stamp (c : Setup) (l : Label c.f) (a : Point) (v : Vertex) (ω : Inputs) : Marked :=
  ⟨v,localValue c.Λ c.r l a v ω/c.β⟩

def rate (c : Setup) (l : Label c.f) (a : Point) (ω : Inputs) :=
  expense c.Λ c.r l a 200 ω/c.β

def switch (c : Setup) (l : Label c.f) (a : Point) (e : Label c.f) (d : Point) (ω : Inputs) :=
  switchExpense c.Λ c.r l a e d 200 ω/c.β

theorem window_of_time (h : |time c v-time c (origin a)| ≤ 200) : InWindow c.f a 200 v := by
  have ht : (0:ℝ) < c.f.layers := by exact_mod_cast c.layers
  rw [origin,time_site,time,show (a.1:ℝ)/c.f.layers = 2*a.1/(2*c.f.layers:ℝ) by
    field_simp,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*c.f.layers),
    div_le_iff₀ (by positivity)] at h
  rw [InWindow]
  exact_mod_cast h

theorem window_near {R : ℕ} (ha : a ∈ box c.f 0 R) :
    region l a 200 ⊆ box c.f 0 (R+307) :=
  fun _ hx => box_add ha (region_subset_box l c.drift.le _ _ hx)

theorem rate_nonneg (c : Setup) (l : Label c.f) (a : Point) (ω : Inputs) : 0 ≤ rate c l a ω :=
  div_nonneg (expense_nonneg _ _ _ _ _ _) c.positive.le

theorem rate_small (h : l.road.mean c.Λ ≤ c.β) (a : Point) :
    Small c.Λ (rate c l a) 50000000 := by
  apply ((expense_small c.valid c.scale c.mean h a 200).div c.positive).mono
  rw [card_marks,div_le_iff₀ c.positive]
  norm_num
  linarith only [c.positive]

theorem rate_uses (ha : a ∈ box c.f 0 100) (l : Label c.f) :
    Uses (box c.f 0 407) (rate c l a) :=
  ((expense_uses c.scale c.Λ c.r l a 200).comp (· / c.β)).mono (window_near ha)

theorem switch_nonneg (c : Setup) (l : Label c.f) (a : Point) (e : Label c.f) (d : Point)
    (ω : Inputs) : 0 ≤ switch c l a e d ω :=
  div_nonneg (switchExpense_nonneg _ _ _ _ _ _ _ _) c.positive.le

theorem switch_small (hl : l.road.mean c.Λ ≤ c.β) (he : e.road.mean c.Λ ≤ c.β)
    (a d : Point) : Small c.Λ (switch c l a e d) 200000000000 := by
  apply ((switchExpense_small c.valid c.scale c.mean hl he a d 200).div c.positive).mono
  rw [card_marks,div_le_iff₀ c.positive]
  norm_num
  linarith only [c.positive]

theorem switch_uses (ha : a ∈ box c.f 0 100) (l e : Label c.f) (d : Point) :
    Uses (box c.f 0 407) (switch c l a e d) :=
  ((switchExpense_uses c.scale c.Λ c.r l a e d 200).comp (· / c.β)).mono (window_near ha)

theorem stamp_regular (c : Setup) (l : Label c.f) (a : Point) (v : Vertex) :
    Regular c.Λ (fun ω => (stamp c l a v ω).value) := by
  have h := localValue_regular c.Λ c.r l a v
  exact ⟨h.meas.div_const _,h.int.div_const _⟩

theorem stamp_uses (ha : a ∈ box c.f 0 100) (l : Label c.f) (hv : InWindow c.f a 200 v) :
    Uses (box c.f 0 407) (fun ω => (stamp c l a v ω).value) :=
  ((localValue_window c.scale c.Λ c.r l hv).comp (· / c.β)).mono (window_near ha)

theorem through_uses (ha : a ∈ box c.f 0 100) (l : Label c.f) (hv : InWindow c.f a 200 v) :
    Uses (box c.f 0 407) (fun ω => Through ((l.route a).site ω) v) := by
  have hi := box_subset_region l a (index_mem c.layers hv)
  have he := visits_uses c.scale l (l.anchor a (index c.f a v)) v
  have hb := he.mono (((box_mono c.drift.le (by decide : 30 ≤ 107)).trans hi).trans
    (window_near ha))
  have hh (ω : Inputs) : Through ((l.route a).site ω) v ↔
      l.Visits (l.anchor a (index c.f a v)) ω v :=
    ⟨Label.visit_index c.layers,fun h => ((l.visit_iff _ _ _ _).mp h).1⟩
  intro ω η h
  exact propext ((hh ω).trans ((Iff.of_eq (hb ω η h)).trans (hh η).symm))

theorem stamp_switch (hl : Through ((l.route a).site ω) v)
    (he : Through ((e.route d).site ω) v)
    (ha : InWindow c.f a 200 v) (hd : InWindow c.f d 200 v) :
    |(stamp c l a v ω).value-(stamp c e d v ω).value| ≤ switch c l a e d ω := by
  simp only [stamp,switch,← sub_div,abs_div,abs_of_pos c.positive]
  exact div_le_div_of_nonneg_right (switch_window c.scale c.Λ c.r hl he ha hd) c.positive.le

theorem run (hv : Through ((l.route a).site ω) v) (hw : Through ((l.route a).site ω) w)
    (ht : time c v ≤ time c w) (ha : InWindow c.f a 200 v) (hb : InWindow c.f a 200 w) :
    ∃ q p, c.Follows ω (stamp c l a v ω) (stamp c l a w ω) q p ∧
      |q| ≤ (time c w-time c v) * rate c l a ω ∧
      ∀ z ∈ v::p, Through ((l.route a).site ω) z := by
  obtain ⟨x,⟨y,p,hp,rfl,hs⟩,hx⟩ := linear_window c.layers c.Λ c.r hv hw
    ((time_le_iff c).mp ht) ha hb
  refine ⟨_,p,⟨y,hp,rfl⟩,?_,hs⟩
  simp only [Setup.cost,Setup.corrected,stamp,rate,← sub_div,← add_div,abs_div,abs_of_pos c.positive,
    ← mul_div_assoc]
  rw [time,time,← sub_div]
  exact div_le_div_of_nonneg_right hx c.positive.le

end
end KPZ.Sharp.Transit
