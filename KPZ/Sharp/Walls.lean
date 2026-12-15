module

public import KPZ.Sharp.Tracking

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Panels Lower

def wall (c : Setup) (i : ℤ) := c.track true (tile i 0)

def OnWall (c : Setup) (i : ℤ) (ω : Inputs) (v : Vertex) :=
  c.On true (tile i 0) ω v

def labelAt (c : Setup) (i : ℤ) (v : Vertex) (ω : Inputs) : Marked :=
  ⟨v,c.value true (tile i 0) v ω⟩

def band (g : Grid) (c : Setup) (k : ℤ) (v : Vertex) :=
  |ordinate g c v-k*g.σ| ≤ g.s/50

def levelTime (g : Grid) (i k : ℤ) := (1-g.s)*i+k*g.σ

def Link (g : Grid) (c : Setup) (i k : ℤ) (ω : Inputs) (a b : Vertex)
    (q : ℝ) (p : List Vertex) :=
  OnWall c i ω a ∧ OnWall c (i+1) ω b ∧
  c.Follows ω (labelAt c i a ω) (labelAt c (i+1) b ω) q p ∧
  ∀ v ∈ a::p, band g c k v

variable {c : Setup} {g : Grid} {i j h k l : ℤ} {ω : Inputs} {a b v : Vertex}
  {q : ℝ} {p : List Vertex}

theorem advance_eq (i j : ℤ) : Junction.advance true (tile i 0) j = tile i j := by
  ext <;> simp [Junction.advance,Junction.orient,mirror,tile]; omega

theorem wall_at (c : Setup) (i j : ℤ) (ω : Inputs) :
    (c.track true (tile i j)).site ω = (wall c i).site ω := by
  rw [Setup.track,← advance_eq,c.base_advance,Label.route_anchor]
  rfl

theorem on_wall (c : Setup) (i j : ℤ) (ω : Inputs) (v : Vertex) :
    c.On true (tile i j) ω v ↔ OnWall c i ω v := by
  rw [Setup.On,wall_at]
  rfl

theorem value_at (c : Setup) (i j : ℤ) (v : Vertex) (ω : Inputs) :
    c.value true (tile i j) v ω = (labelAt c i v ω).value := by
  rw [Setup.value,← advance_eq,c.base_advance,localValue_anchor c.layers]
  rfl

theorem on_shift (c : Setup) (i j h : ℤ) (ω : Inputs) (v : Vertex) :
    OnWall c (i+j) ω (v.shift (c.base (tile j h))) ↔
      OnWall c i (Road.shift (c.base (tile j h)) ω) v := by
  simpa only [tile_add,zero_add,on_wall] using
    c.on_translate true (tile i 0) (tile j h) ω v

theorem label_shift (c : Setup) (i j h : ℤ) (ω : Inputs) (v : Vertex) :
    labelAt c (i+j) (v.shift (c.base (tile j h))) ω =
      (labelAt c i v (Road.shift (c.base (tile j h)) ω)).shift (c.base (tile j h)) := by
  have he := c.value_translate true (tile i 0) (tile j h) v ω
  rw [tile_add,zero_add,value_at] at he
  exact congrArg (Marked.mk _) he

theorem OnWall.along_bound (h : OnWall c i ω v) (hg : FrameAt g c) :
    |along c v-i| ≤ g.s/1000 := by
  have hv := hg.tracks (s := true) (p := c.base (tile i 0)) h
  have he : normal c true (origin (c.base (tile i 0))) = i := by
    rw [normal,ite_eq_left rfl,along,(origin_coords c i 0).1,(origin_coords c i 0).2]
    ring
  rw [he] at hv
  exact hv

theorem OnWall.time_bound (h : OnWall c i ω v) (hg : FrameAt g c)
    (hb : band g c k v) : |time c v-levelTime g i k| ≤ g.s/40 := by
  have he := mul_le_mul_of_nonneg_left (h.along_bound hg) g.remaining.le
  rw [← abs_of_pos g.remaining,← abs_mul,abs_of_pos g.remaining,mul_sub,
    along_eq] at he
  rw [levelTime,abs_le]
  rw [band,abs_le] at hb
  constructor <;> linarith only [abs_le.mp he,hb,g.s_pos,sq_nonneg g.s]

theorem Link.last (h : Link g c i k ω a b q p) : b ∈ a::p :=
  h.2.2.1.choose_spec.1.last

theorem Link.bounds (h : Link g c i k ω a b q p) (hg : FrameAt g c) (hv : v ∈ a::p) :
    levelTime g i k-g.s/40 ≤ time c v ∧ time c v ≤ levelTime g (i+1) k+g.s/40 ∧
      (i:ℝ)-g.s/10 ≤ along c v ∧ along c v ≤ (i:ℝ)+1+g.s/10 := by
  obtain ⟨ha,hb,hf,hd⟩ := h
  have h₁ := hf.between hv
  have ht := (abs_le.mp (ha.time_bound hg (hd _ List.mem_cons_self))).1
  have hu := (abs_le.mp (hb.time_bound hg (hd _ hf.choose_spec.1.last))).2
  have hl : levelTime g i k-g.s/40 ≤ time c v := by
    linarith only [ht,time_mono c (v := a) h₁.1]
  have hr : time c v ≤ levelTime g (i+1) k+g.s/40 := by
    linarith only [hu,time_mono c (w := b) h₁.2]
  refine ⟨hl,hr,?_,?_⟩ <;>
    apply le_of_mul_le_mul_left _ g.remaining <;> rw [along_eq g c v] <;>
    simp only [levelTime,Int.cast_add,Int.cast_one] at hl hr <;>
    linarith only [hl,hr,abs_le.mp (hd _ hv),g.s_pos,
      mul_le_mul_of_nonneg_left g.s_le g.s_pos.le]

end
end KPZ.Sharp
