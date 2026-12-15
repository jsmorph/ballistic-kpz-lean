module

public import KPZ.Sharp.Transit.Ordinary

@[expose] public section

namespace KPZ.Sharp.Transit

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Packing Output

variable {g : Grid} {c : Setup} {s : Bool} {u : Fin g.rows} {i j k : ℤ}
  {v w : Vertex} {ω η : Inputs} {a : Point} {l : Label c.f}

def chargeBound (c : Setup) (u : Fin g.rows) (s : Bool) (ω : Inputs) :=
  ordinary c u s (viewAt c u s ω)

theorem chargeBound_small (c : Setup) (u : Fin g.rows) (s : Bool) :
    Small c.Λ (chargeBound c u s) costBound :=
  sample_small (ordinary_small c u s) _ _ _

theorem chargeBound_uses (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) :
    Uses (box c.f 0 407) (chargeBound c u s) :=
  sample_uses (ordinary_uses hg u s) _ _ _ _

theorem road_corridor (hg : FrameAt g c)
    (hv : Through (((auxiliary g c s).route (start c u s)).site ω) v) :
    v ∈ corridor g c (Choice.center u) := by
  rw [corridor,Set.mem_ofPred_eq,abs_le]
  constructor <;> linarith only [abs_le.mp (auxiliary_track hg (start_across hg u s) hv),
    height_bounds u s,g.s_pos]

theorem observed_run (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) :
    ∃ q p, c.Follows ω (observed hg u s ω) (slotMark c (observed hg u s) 1 ω) q p ∧
      |q| ≤ chargeBound c u s ω ∧ ∀ z ∈ (observed hg u s ω).point::p,
        Through (((auxiliary g c s).route (start c u s)).site ω) z := by
  obtain ⟨q,p,hp,hq,hs⟩ := ordinary_run hg u s (viewAt c u s ω)
  rw [observed_shift,road_seen hg]
  exact ⟨q,p,follows_sample (g := g) (s := s) (b := height u s) hp
    (fun _ hv => (road_track hg (hs _ hv)).trans (by linarith [g.s_pos])),hq,hs⟩

theorem observed_spend (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) :
    Spend g c (Choice.center u) ω (observed hg u s ω) (slotMark c (observed hg u s) 1 ω)
      (chargeBound c u s ω) := by
  obtain ⟨q,p,hp,hq,hs⟩ := observed_run hg u s ω
  exact ⟨_,p,hp,fun _ hv => road_corridor hg (hs _ hv),(le_abs_self _).trans hq⟩

theorem issued_shift (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) (i : ℤ) :
    slotMark c (issued hg u s) i ω = stamp c (auxiliary g c s) (start c u s)
      (slotMark c (observed hg u s) i ω).point ω :=
  stamp_slot (l := auxiliary g c s) rfl _ _ _ _

theorem observed_through (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) (i : ℤ) :
    Through (((auxiliary g c s).route (start c u s)).site ω)
      (slotMark c (observed hg u s) i ω).point := by
  rw [observed_shift,road_seen hg]
  exact raw_through _ _ _ _ _

theorem observed_time (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) (i : ℤ) :
    |time c (slotMark c (observed hg u s) i ω).point-(i+height u s)| ≤ g.s/500 := by
  rw [observed_shift]
  exact raw_time _ _ _ _ _

theorem observed_window (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs)
    (hi : |i| ≤ 100) :
    InWindow c.f (start c u s) 200 (slotMark c (observed hg u s) i ω).point := by
  rw [observed_shift]
  exact raw_window _ _ _ _ hi

theorem issued_run (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) :
    ∃ q p, c.Follows ω (issued hg u s ω) (slotMark c (issued hg u s) 1 ω) q p ∧
      |q| ≤ 2*rate c (auxiliary g c s) (start c u s) ω ∧ ∀ z ∈ (issued hg u s ω).point::p,
        Through (((auxiliary g c s).route (start c u s)).site ω) z := by
  have h₀ := abs_le.mp (observed_time hg u s ω 0)
  have h₁ := abs_le.mp (observed_time hg u s ω 1)
  rw [Int.cast_zero,slotMark_zero] at h₀
  rw [Int.cast_one] at h₁
  have hv := observed_through hg u s ω 0
  have hw := observed_window hg u s ω (i := 0) (by decide)
  rw [slotMark_zero] at hv hw
  obtain ⟨q,p,hp,hq,hs⟩ := run hv (observed_through hg u s ω 1)
    (by linarith only [h₀,h₁,g.s_le]) hw (observed_window hg u s ω (i := 1) (by decide))
  rw [issued_shift]
  exact ⟨q,p,hp,hq.trans (mul_le_mul_of_nonneg_right (by linarith only [h₀,h₁,g.s_le])
    (rate_nonneg _ _ _ _)),hs⟩

theorem gap_slot (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) :
    |gap hg u s ω-gap hg u s (later c 1 ω)| ≤
      chargeBound c u s ω + 2*rate c (auxiliary g c s) (start c u s) ω := by
  obtain ⟨q,p,hp,hq,hs⟩ := observed_run hg u s ω
  obtain ⟨r,t,ht,hr,hu⟩ := issued_run hg u s ω
  have ha : (observed hg u s ω).point = (issued hg u s ω).point := (issued_point hg u s ω).symm
  have hb : (slotMark c (observed hg u s) 1 ω).point =
      (slotMark c (issued hg u s) 1 ω).point := by
    simp only [slotMark,Marked.shift,issued_point]
  have he := compare_prices ha hb hp ht hs hu
  simp only [slotMark,Marked.shift] at he
  rw [gap,gap,he]
  exact (abs_sub _ _).trans (add_le_add hq hr)


theorem gap_step (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) :
    Small c.Λ (fun ω => gap hg u s ω - gap hg u s (later c 1 ω)) (2*costBound) := by
  have ht := gap_regular hg u s
  have hr := ht.sub (regular_later ht 1)
  have hh := (chargeBound_small c u s).add
    (small_mul (rate_small (auxiliary_mean hg s) (start c u s)) (by norm_num : (0:ℝ) ≤ 2))
  refine ⟨hr,(integral_mono hr.int.abs hh.int.abs ?_).trans
    (hh.bound.trans (by norm_num [costBound]))⟩
  exact fun ω => (gap_slot hg u s ω).trans (le_abs_self _)

end
end KPZ.Sharp.Transit
