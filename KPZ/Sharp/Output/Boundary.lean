module

public import KPZ.Sharp.Output.Rule
public import KPZ.Sharp.Output.Renewal

@[expose] public section

namespace KPZ.Sharp.Output

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower

namespace Route

variable {g : Grid} {c : Setup} {b : ℝ} (r : Route g c b) {ω η : Inputs}
  {i j : ℤ} {v : Vertex} {p : List Vertex} {q : ℝ}

def cut (c : Setup) := -3*(c.f.layers:ℤ)

def area (ω : Inputs) := costBetween c.Λ ω.1 (r.site ω) (cut c) (after (r.m ω).point)

def boundary (ω : Inputs) :=
  (r.area ω-overhead c.Λ (r.m ω).point)/c.β-(r.m ω).value

theorem after_bounds (ω : Inputs) :
    cut c ≤ after (r.m ω).point ∧ after (r.m ω).point ≤ 3*(c.f.layers:ℤ) := by
  have hl := abs_le.mp (r.near ω)
  have hb := abs_le.mp r.center
  have hd : (0:ℝ) < c.f.layers := by exact_mod_cast c.layers
  have he : (-3:ℝ) ≤ time c (r.m ω).point ∧ time c (r.m ω).point ≤ 3 := by
    constructor <;> linarith only [hl,hb]
  rw [time,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)] at he
  have h₁ : -3*(2*(c.f.layers:ℤ)) ≤ (r.m ω).point.height := by exact_mod_cast he.1
  have h₂ : (r.m ω).point.height ≤ 3*(2*(c.f.layers:ℤ)) := by exact_mod_cast he.2
  have := before_after (r.m ω).point
  unfold cut
  omega

theorem area_regular : Regular c.Λ r.area := by
  have hm := (measurable_of_countable after).comp r.point
  have hf : (Set.range (fun ω => after (r.m ω).point)).Finite :=
    (Set.finite_Icc (cut c) (3*(c.f.layers:ℤ))).subset
      (Set.range_subset_iff.mpr fun ω => r.after_bounds ω)
  have hh := finite_choice (μ := inputs c.Λ) hm hf
    (g := fun t => r.trip (cut c) (t-cut c).toNat)
    (fun _ => (r.trip_regular _ _).meas) (fun _ => (r.trip_regular _ _).int)
  exact ⟨hh.1,hh.2⟩

theorem boundary_regular : Regular c.Λ r.boundary := by
  have hh : Regular c.Λ (fun ω => overhead c.Λ (r.m ω).point) := by
    have hm := (measurable_of_countable (overhead c.Λ)).comp r.point
    have hf : (Set.range (fun ω => overhead c.Λ (r.m ω).point)).Finite := by
      apply ((Set.finite_singleton 0).insert (Penalty.v c.Λ*(tau c.Λ:ℝ)/2)).subset
      rintro _ ⟨ω,rfl⟩
      dsimp only
      cases (r.m ω).point <;> simp [overhead]
    exact ⟨hm,(finite_choice (μ := inputs c.Λ) hm hf (g := fun x _ => x)
      (fun _ => measurable_const) (fun _ => integrable_const _)).2⟩
  have hx := r.area_regular.sub hh
  exact ⟨(hx.meas.div_const _).sub r.value.meas,(hx.int.div_const _).sub r.value.int⟩

theorem stop_after (ω : Inputs) :
    after (r.stop ω).point = after (r.m (later c (r.groups.size ω) ω)).point +
      (slot c (r.groups.size ω)).1 := shift_after _ _

theorem stop_overhead (ω : Inputs) :
    overhead c.Λ (r.stop ω).point = overhead c.Λ (r.m (later c (r.groups.size ω) ω)).point :=
  shift_overhead _ _ _

theorem area_identity (ω : Inputs) :
    r.trip (cut c) (r.groups.size ω*c.f.layers) ω + r.area (later c (r.groups.size ω) ω) =
      r.area ω + costBetween c.Λ ω.1 (r.site ω) (after (r.m ω).point) (after (r.stop ω).point) := by
  let k := r.groups.size ω
  let j := cut c+(slot c k).1
  have he : cut c ≤ j := le_add_of_nonneg_right (by rw [slot_eq]; simp; positivity)
  have hj : j ≤ after (r.stop ω).point := by
    rw [r.stop_after]
    exact add_le_add_left (r.after_bounds _).1 _
  have hk := after_mono (r.path_walk ω).time
  rw [← show costBetween c.Λ ω.1 (r.site ω) (cut c) (after (r.m ω).point) = r.area ω from rfl,
    ← costBetween_add _ _ _ (r.after_bounds ω).1 hk,costBetween_add _ _ _ he hj]
  congr 1
  · simp only [costBetween,j,k,slot_eq,add_sub_cancel_left,← Nat.cast_mul,Int.toNat_natCast,trip]
  rw [r.stop_after]
  change r.area (later c k ω) = costBetween _ _ _ (cut c+(slot c k).1)
    (after (r.m (later c k ω)).point + (slot c k).1)
  rw [costBetween,add_sub_add_right_eq_sub]
  exact (r.trip_shift _ _ _ _).symm

theorem boundary_le (h : r.groups.active ω) :
    r.trip (cut c) (r.groups.size ω*c.f.layers) ω / c.β +
      r.boundary (later c (r.groups.size ω) ω)-r.boundary ω ≤
        c.cost (r.m ω) (r.stop ω) (r.reward ω) := by
  have hx := (matched_cost (r.path_walk ω) (r.matches_path h)).2
  have hh := r.area_identity ω
  rw [r.stop_overhead] at hx
  have he : (r.stop ω).value = (r.m (later c (r.groups.size ω) ω)).value := rfl
  rw [boundary,boundary,Setup.cost,Setup.corrected,he]
  rw [← mul_le_mul_iff_left₀ c.positive]
  simp only [add_mul,sub_mul,div_mul_cancel₀ _ c.positive.ne']
  linarith only [hx,hh]

end Route

end
end KPZ.Sharp.Output
