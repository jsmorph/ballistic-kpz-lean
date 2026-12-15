module

public import KPZ.SelectedPaths.Geometry
public import KPZ.Sharp.Shift

@[expose] public section

namespace KPZ.SelectedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω : Inputs} {u M a ε δ H p K : ℝ}
  {U : Ultrafilter ℕ} {C : ℕ → Setup}

def start (T : ℕ) (u b : ℝ) : Point := (-(T:ℤ),⌊b-u*T⌋)

def finishAt (T : ℕ) (u b : ℝ) : Point := finish (2*T) ⌊u*(2*T:ℕ)⌋ + start T u b

def lane (c : Setup) (T : ℕ) (δ u b : ℝ) :=
  box c (32*T) ∩ tube c u b (δ*T)

def costBound (a δ : ℝ) (T : ℕ) := (a+δ/8)*(↑(2*T):ℝ)

def Reached (c : Setup) (P T : ℕ) (a δ u b : ℝ) (ω : Inputs) :=
  Travel c P ω (start T u b) (finishAt T u b) (costBound a δ T) (lane c T δ u b)

variable {b r : ℝ} {z : Point} {v : Vertex}

theorem start_time (c : Setup) (P T : ℕ) (u b : ℝ) (ω : Inputs) (ht : 32000 ≤ T) :
    -(2*T:ℝ) ≤ time c (c.node P (start T u b) ω) ∧
      time c (c.node P (start T u b) ω) ≤ -(T:ℝ)/2 := by
  have h := c.node_row P (start T u b) ω
  have hh : |(c.row (c.node P (start T u b) ω):ℝ)+T| ≤ 15503 := by
    simpa only [start,sub_neg_eq_add,Int.cast_neg,Int.cast_natCast] using (show |(c.row (c.node P (start T u b) ω):ℝ) -
      ((start T u b).1:ℝ)| ≤ 15503 by exact_mod_cast h)
  constructor <;> linarith only [abs_le.mp hh,time_bounds c (c.node P (start T u b) ω),
    (show (32000:ℝ) ≤ T by exact_mod_cast ht)]

theorem finish_time (c : Setup) (P T : ℕ) (u b : ℝ) (ω : Inputs) (ht : 32000 ≤ T) :
    (T:ℝ)/2 ≤ time c (c.node P (finishAt T u b) ω) ∧
      time c (c.node P (finishAt T u b) ω) ≤ (2*T:ℝ) := by
  have h := c.node_row P (finishAt T u b) ω
  have he : (finishAt T u b).1 = T := by simp only [finishAt,finish,Prod.fst_add,start]; omega
  rw [he] at h
  have hh : |(c.row (c.node P (finishAt T u b) ω):ℝ)-T| ≤ 15503 := by exact_mod_cast h
  constructor <;> linarith only [abs_le.mp hh,time_bounds c (c.node P (finishAt T u b) ω),
    (show (32000:ℝ) ≤ T by exact_mod_cast ht)]

theorem join_distance (ht : 1 ≤ T) (hu : 0 ≤ u) (hu' : u ≤ 2)
    (hb : |b| ≤ 3*T) (hr : |r| ≤ 3*T) :
    Lattice.distance (start T u b) (finishAt T u r) ≤ 20*T := by
  rw [distance_bounds]
  constructor
  · simp only [finishAt,finish,Prod.fst_add,start,abs_le]; omega
  have hv := mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg T)
  have h := mul_nonneg hu (Nat.cast_nonneg (α := ℝ) T)
  have he := Int.floor_le (u*(↑(2*T):ℝ))
  have hf := Int.lt_floor_add_one (u*(↑(2*T):ℝ))
  push_cast at he hf
  simp only [finishAt,finish,Prod.snd_add,start]
  have hh : |(⌊u*(2*T:ℝ)⌋:ℝ)+(⌊r-u*T⌋:ℝ)-(⌊b-u*T⌋:ℝ)| ≤ 20*T := by
    rw [abs_le]
    constructor <;> linarith only [he,hf,Int.floor_le (r-u*T),Int.floor_le (b-u*T),
      Int.lt_floor_add_one (r-u*T),Int.lt_floor_add_one (b-u*T),abs_le.mp hb,abs_le.mp hr,
      hv,h,show 1 ≤ (T:ℝ) by exact_mod_cast ht]
  push_cast
  exact_mod_cast hh

theorem shifted_offset (c : Setup) (u b : ℝ) (T : ℕ) (v : Vertex) :
    offset c u (v.shift (c.base (start T u b))) =
      offset c u v + (⌊b-u*T⌋:ℝ) + u*T := by
  have ht := c.layers
  have hd := c.drift
  rw [offset,offset,Sharp.time_shift,Sharp.space_shift]
  simp only [Setup.base,start,Int.cast_mul,Int.cast_natCast,Int.cast_neg]
  field_simp
  ring

theorem translated (ht : 32000 ≤ T) (hu : 0 ≤ u) (hu' : u ≤ 2)
    (hδ : δ ≤ 1/16) (hL : 16 ≤ δ*T) (hb : |b| ≤ 3*T)
    (h : Realize.Reaches c P (2*T) u a (δ/8) ⌊u*(↑(2*T):ℝ)⌋
      (shift (c.base (start T u b)) ω)) :
    Reached c P T a δ u b ω := by
  have ht' : 1+|u| ≤ δ/4/2*(↑(2*T):ℝ) := by
    rw [abs_of_nonneg hu,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hu',hL]
  have h' : Travel c P ω (start T u b) (finishAt T u b) (costBound a δ T)
      (tube c u b (δ*T)) := by
    rw [← zero_add (start T u b)]
    apply Travel.translate (z := start T u b) h
    intro v hv
    have hv' := tube_error c v (ξ := δ/4) (by rw [show δ/4/2=δ/8 by ring]; exact hv) ht'
    change |offset c u _ - b| ≤ δ*T
    rw [shifted_offset,offset,abs_le]
    rw [Nat.cast_mul,Nat.cast_ofNat] at hv'
    constructor <;> linarith only [abs_le.mp hv',hL,Int.floor_le (b-u*T),
      Int.lt_floor_add_one (b-u*T)]
  obtain ⟨q,w,hq,hc,hw⟩ := h'
  refine ⟨_,_,hq,hc,fun v hv => ⟨?_,hw v hv⟩⟩
  have hl := (start_time c P T u b ω ht).1
  have hr := (finish_time c P T u b ω ht).2
  obtain ⟨h₀,h₁⟩ := hq.between hv
  have hx := hl.trans (Sharp.time_mono c h₀)
  have hy := (Sharp.time_mono c h₁).trans hr
  have hz : |time c v| ≤ 2*T := abs_le.mpr ⟨hx,hy⟩
  refine ⟨hz.trans (by linarith only [Nat.cast_nonneg (α := ℝ) T]),?_⟩
  have hs : |u*time c v| ≤ 2*(2*T) := by
    rw [abs_mul,abs_of_nonneg hu]
    exact mul_le_mul hu' hz (abs_nonneg _) (by norm_num)
  have hh := abs_le.mp (Set.mem_ofPred.mp (hw v hv))
  unfold offset at hh
  rw [abs_le]
  constructor <;> linarith only [hh,abs_le.mp hs,abs_le.mp hb,
    mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg T),Nat.cast_nonneg (α := ℝ) T]

theorem reach_error (ht : 32000 ≤ T) (hu : 0 ≤ u) (hu' : u ≤ 2)
    (hδ : δ ≤ 1/16) (hL : 16 ≤ δ*T) (hb : |b| ≤ 3*T)
    (h : (inputs c.Λ).real {ω | ¬ Realize.Reaches c P (2*T) u a (δ/8) ⌊u*(↑(2*T):ℝ)⌋ ω} ≤ p) :
    (inputs c.Λ).real {ω | ¬Reached c P T a δ u b ω} ≤ p := by
  apply le_trans _ ((ENNReal.toReal_mono (measure_ne_top _ _)
    ((shift_law c.Λ (c.base (start T u b))).measure_preimage_le
      {ω | ¬ Realize.Reaches c P (2*T) u a (δ/8) ⌊u*(↑(2*T):ℝ)⌋ ω})).trans h)
  exact measureReal_mono (fun _ hf h' => hf (translated ht hu hu' hδ hL hb h')) (measure_ne_top _ _)

end
end KPZ.SelectedPaths
