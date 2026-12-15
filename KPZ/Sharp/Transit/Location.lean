module

public import KPZ.Sharp.Choice.Improve
public import KPZ.Sharp.Packing.Roads

@[expose] public section

namespace KPZ.Sharp.Transit

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Packing Output

variable {g : Grid} {c : Setup} {s : Bool} {u : Fin g.rows} {i j k : ℤ}
  {v w : Vertex} {ω η : Inputs} {a : Point} {l : Label c.f}

def height (u : Fin g.rows) (s : Bool) := Choice.center u + if s then 10*g.s else 0

def start (c : Setup) (u : Fin g.rows) (s : Bool) : Point :=
  (⌊height u s*c.f.layers⌋,⌊-height u s*c.f.drift⌋)

def road (c : Setup) (u : Fin g.rows) (s : Bool) := (c.label false).route (start c u s)

def viewAt (c : Setup) (u : Fin g.rows) (s : Bool) := sample g c (height u s) s

theorem center_bounds (u : Fin g.rows) : |Choice.center u| ≤ 1 := by
  rw [Choice.center,abs_le]
  constructor <;> linarith only [phase_bounds u,g.s_le,g.s_pos]

@[simp] theorem height_false (u : Fin g.rows) : height u false = Choice.center u := by
  simp [height]

@[simp] theorem height_true (u : Fin g.rows) :
    height u true = Choice.center u + 10*g.s := by simp [height]

theorem height_bounds (u : Fin g.rows) (s : Bool) :
    0 ≤ height u s-Choice.center u ∧ height u s-Choice.center u ≤ 10*g.s := by
  cases s <;> simp only [height_false,height_true] <;> constructor <;> linarith [g.s_pos]

theorem height_le (u : Fin g.rows) (s : Bool) : |height u s| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (center_bounds u),height_bounds u s,g.s_le]

theorem height_integral (u : Fin g.rows) (s : Bool) :
    ∃ j : ℤ, height u s = j*g.σ := by
  refine ⟨(u.val:ℤ)-6400 + if s then 128000 else 0,?_⟩
  cases s <;> simp only [height_false,height_true,Choice.center,Bool.false_eq_true,ite_false,
    ite_true,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat,Int.cast_zero] <;>
    linarith only [g.s_eq]

theorem scaled_floor {x : ℝ} (hx : ∃ j : ℤ, x = j*g.σ) {k : ℤ} (hk : (g.rows:ℤ) ∣ k) :
    (⌊x*k⌋:ℝ) = x*k := by
  obtain ⟨j,rfl⟩ := hx
  obtain ⟨m,rfl⟩ := hk
  have he : j*g.σ*((g.rows*m:ℤ):ℝ) = ((j*m:ℤ):ℝ) := by
    push_cast
    linarith only [congrArg (fun x : ℝ => j*x*m) g.σ_mul]
  rw [he,Int.floor_intCast]

theorem start_coords (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) :
    ((start c u s).1:ℝ) = height u s*c.f.layers ∧
      ((start c u s).2:ℝ) = -height u s*c.f.drift := by
  obtain ⟨j,hj⟩ := height_integral u s
  refine ⟨?_,scaled_floor (g := g) ⟨-j,by rw [hj,Int.cast_neg,neg_mul]⟩ hg.space_int⟩
  simpa only [Int.cast_natCast,start] using scaled_floor (height_integral u s)
    (k := c.f.layers) (by exact_mod_cast hg.time_int)

theorem start_time (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) :
    time c (origin (start c u s)) = height u s := by
  rw [origin,time_site,(start_coords hg u s).1,mul_div_cancel_right₀ _
    (Nat.cast_pos.mpr c.layers).ne']

theorem start_across (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) :
    across c (origin (start c u s)) = height u s := by
  rw [across,start_time hg,origin,space_site,(start_coords hg u s).2,
    mul_div_cancel_right₀ _ c.scale.drift_real.ne']
  ring

theorem start_near (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) :
    start c u s ∈ box c.f 0 2 := by
  have ht : (0:ℝ) < c.f.layers := by exact_mod_cast c.layers
  simp only [box,Set.mem_ofPred_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,Nat.cast_ofNat]
  constructor <;> rw [← Int.cast_le (R := ℝ),Int.cast_abs,Int.cast_mul,Int.cast_ofNat]
  · rw [(start_coords hg u s).1,abs_mul,Int.cast_natCast,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_right (height_le _ _) ht.le
  rw [(start_coords hg u s).2,abs_mul,abs_neg,abs_of_pos c.scale.drift_real]
  exact mul_le_mul_of_nonneg_right (height_le _ _) c.scale.drift_real.le

theorem road_track (hg : FrameAt g c) (hv : Through ((road c u s).site ω) v) :
    |across c v-height u s| ≤ g.s/1000 := by
  rw [← start_across hg u s]
  exact hg.tracks (p := start c u s) (s := false) hv

theorem road_seen (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) :
    ((auxiliary g c s).route (start c u s)).site ω =
      (road c u s).site (viewAt c u s ω) :=
  auxiliary_site (start_across hg u s) _ _ _

theorem viewAt_law (c : Setup) (u : Fin g.rows) (s : Bool) :
    MeasurePreserving (viewAt c u s) (inputs c.Λ) (inputs c.Λ) := sample_law _ _ _ _

theorem viewAt_later (c : Setup) (u : Fin g.rows) (s : Bool) (ω : Inputs) (i : ℤ) :
    viewAt c u s (later c i ω) = later c i (viewAt c u s ω) := sample_later _ _ _ _ _ _

end
end KPZ.Sharp.Transit
