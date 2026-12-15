module

public import KPZ.SelectedPaths.Arms.Seeds

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower Sharp

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω η : Inputs} {g : Grid}
  {i j k t : ℤ} {u v w : Vertex} {q A B h ζ δ ε : ℝ}

structure Wall (g : Grid) where
  phase : Fin g.rows
  signed : Bool

def fresh (p : Fin g.rows) : Wall g := ⟨p,true⟩

def common (g : Grid) (i k : ℤ) : Wall g := ⟨phase g i k,false⟩

namespace Wall

variable (d : Wall g)

def foot (c : Setup) (i k : ℤ) : Point := place g c i (k-d.phase.val)

def road (c : Setup) (i k : ℤ) := (c.label true).route (d.foot c i k)

def Hit (c : Setup) (i k : ℤ) (ω : Inputs) (v : Vertex) :=
  Through ((d.road c i k).site ω) v

def center (c : Setup) (i k : ℤ) (ω : Inputs) :=
  Panels.pointAt ((d.road c i k).site ω) (place g c i k).1

def charge (c : Setup) (i k t : ℤ) :=
  bias c.Λ c.r (c.label true) (d.foot c i k) 4 t

def tag (c : Setup) (i k : ℤ) (v : Vertex) (ω : Inputs) : Marked :=
  ⟨v,(localValue c.Λ c.r (c.label true) (d.foot c i k) v ω +
    if d.signed then d.charge c i k v.height ω - d.charge c i k (2*(place g c i k).1) ω
    else 0)/c.β⟩

theorem measurable_hit (c : Setup) (i k : ℤ) (v : Vertex) :
    Measurable (fun ω => d.Hit c i k ω v) :=
  measurableSet_setOfPred.mp (through_measurable _ _)

theorem measurable_tag (c : Setup) (i k : ℤ) (v : Vertex) :
    Measurable (fun ω => (d.tag c i k v ω).value) := by
  have h (t : ℤ) : Measurable (d.charge c i k t) := bias_measurable _ _ _ _ _ _
  simp only [tag]
  refine Measurable.div_const (Measurable.add (localValue_regular _ _ _ _ _).meas ?_) _
  split <;> first | exact measurable_const | exact (h _).sub (h _)

theorem foot_shift (c : Setup) (i k j t : ℤ) :
    d.foot c (i+j) (k+t) = d.foot c i k + place g c j t := by
  rw [foot,foot,show k+t-d.phase.val = k-d.phase.val+t by omega,place_add]

theorem hit_shift (c : Setup) (i k j t : ℤ) (ω : Inputs) (v : Vertex) :
    d.Hit c (i+j) (k+t) ω (v.shift (place g c j t)) ↔
      d.Hit c i k (Road.shift (place g c j t) ω) v := by
  rw [Hit,Hit,road,road,d.foot_shift,Label.through_translate]

theorem tag_shift (c : Setup) (i k j t : ℤ) (ω : Inputs) (v : Vertex) :
    d.tag c (i+j) (k+t) (v.shift (place g c j t)) ω =
      (d.tag c i k v (Road.shift (place g c j t) ω)).shift (place g c j t) := by
  simp only [tag,Marked.shift,charge,d.foot_shift,place_add g c i j,Prod.fst_add,mul_add,
    Vertex.shift_height,localValue_translate,bias_translate]

theorem center_time (hg : FrameAt g c) (i k : ℤ) (ω : Inputs) :
    time c (d.center c i k ω) = levelTime g i k := by
  rw [center,Panels.pointAt,time_site,← (place_coords hg i k).1,origin,time_site]

theorem window (hg : FrameAt g c) (ht : |time c v-levelTime g i k| ≤ 1) :
    InWindow c.f (d.foot c i k) 4 v := by
  let p := d.foot c i k
  have hp : time c (origin p) = levelTime g i k - d.phase.val*g.σ := by
    rw [show p = d.foot c i k from rfl,foot,(place_coords hg i _).1,levelTime,levelTime,
      Int.cast_sub,Int.cast_natCast]; ring
  have he : |time c v - time c (origin p)| ≤ 4 := by
    rw [hp,abs_le]
    constructor <;> linarith only [abs_le.mp ht,phase_bounds d.phase]
  rw [time,time,← sub_div,abs_div,abs_of_pos (by have := c.layers; positivity :
    0 < 2*(c.f.layers:ℝ)),div_le_iff₀ (by have := c.layers; positivity)] at he
  change |v.height-2*p.1| ≤ ((4:ℕ):ℤ)*(2*(c.f.layers:ℤ))
  simp only [show (origin p).height = 2*p.1 from rfl,Int.cast_mul,Int.cast_ofNat] at he
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  exact he

theorem common_hit (hg : FrameAt g c) (i k : ℤ) (ω : Inputs) (v : Vertex) :
    (common g i k).Hit c i k ω v ↔ OnWall c i ω v := by
  rw [Hit,road,foot,common,place_turns hg]
  exact on_wall _ _ _ _ _

theorem common_tag (hg : FrameAt g c) (i k : ℤ) (ω : Inputs) (v : Vertex) :
    (common g i k).tag c i k v ω = labelAt c i v ω := by
  simp only [tag,foot,common,place_turns hg,Bool.false_eq_true,ite_false,add_zero]
  exact congrArg (Marked.mk v) (value_at _ _ _ _ _)

variable {d}

theorem Hit.along (h : d.Hit c i k ω v) (hg : FrameAt g c) :
    |Sharp.along c v-i| ≤ g.s/1000 := by
  have hh := hg.tracks (s := true) (p := d.foot c i k) h
  simpa only [normal,foot,ite_true,along_place hg] using hh

theorem Hit.time (h : d.Hit c i k ω v) (hg : FrameAt g c) (hb : Sharp.band g c k v) :
    |Lower.time c v-levelTime g i k| ≤ g.s/40 := by
  have he := mul_le_mul_of_nonneg_left (h.along hg) g.remaining.le
  rw [← abs_of_pos g.remaining,← abs_mul,abs_of_pos g.remaining,mul_sub,along_eq] at he
  rw [levelTime,abs_le]
  rw [Sharp.band,abs_le] at hb
  constructor <;> linarith only [abs_le.mp he,hb,g.s_pos,sq_nonneg g.s]

theorem Hit.in_window (h : d.Hit c i k ω v) (hg : FrameAt g c) (hb : Sharp.band g c k v) :
    InWindow c.f (d.foot c i k) 4 v :=
  d.window hg ((h.time hg hb).trans (by linarith only [g.s_le]))

end Wall

end
end KPZ.SelectedPaths.Arms
