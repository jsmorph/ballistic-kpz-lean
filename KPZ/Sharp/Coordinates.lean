module

public import KPZ.Sharp.Params

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Panels Lower

def along (c : Setup) (v : Vertex) := (time c v + space c v)/2

def across (c : Setup) (v : Vertex) := (time c v - space c v)/2

def ordinate (g : Grid) (c : Setup) (v : Vertex) := across c v + g.s*along c v

def siteAt (c : Setup) (X : ℤ → ℤ) (i : ℕ) := pointAt X (Panels.layer c i)

variable {c d : Setup} {g : Grid} {i j m : ℕ} {v w : Vertex} {X : ℤ → ℤ}

theorem time_eq (c : Setup) (v : Vertex) : time c v = along c v + across c v := by
  unfold along across; ring

theorem space_eq (c : Setup) (v : Vertex) : space c v = along c v - across c v := by
  unfold along across; ring

theorem ordinate_eq (g : Grid) (c : Setup) (v : Vertex) :
    ordinate g c v = (1-g.s)/2*(g.speed*time c v-space c v) := by
  have := g.remaining
  unfold ordinate across along Grid.speed
  field_simp
  ring

theorem along_eq (g : Grid) (c : Setup) (v : Vertex) :
    (1-g.s)*along c v = time c v-ordinate g c v := by unfold ordinate across along; ring

theorem time_mono (c : Setup) (h : v.height ≤ w.height) : time c v ≤ time c w :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by positivity)

theorem time_le_iff (c : Setup) : time c v ≤ time c w ↔ v.height ≤ w.height := by
  have := c.layers
  rw [time,time,div_le_div_iff_of_pos_right (by positivity),Int.cast_le]

theorem time_site (c : Setup) (t x : ℤ) : time c (.site t x) = t/(c.f.layers:ℝ) := by
  rw [time,Vertex.height]
  push_cast
  field_simp

theorem space_site (c : Setup) (t x : ℤ) : space c (.site t x) = x/(c.f.drift:ℝ) := by
  rw [space,Vertex.position]
  push_cast
  field_simp

theorem time_at (c : Setup) (X : ℤ → ℤ) (i : ℕ) : time c (siteAt c X i) = i := by
  rw [siteAt,pointAt,time_site,Panels.layer]
  have := c.layers
  push_cast
  field_simp

theorem space_at (c : Setup) (X : ℤ → ℤ) (i : ℕ) :
    space c (siteAt c X i) = X (Panels.layer c i)/(c.f.drift:ℝ) := space_site _ _ _

theorem at_here (c : Setup) (X : ℤ → ℤ) {i j k : ℕ} (hi : i ≤ k) (hj : k ≤ j) :
    Here c X i j (siteAt c X k) :=
  ⟨rfl,mul_le_mul_of_nonneg_left ((layer_mono c).monotone hi) (by norm_num),
    mul_le_mul_of_nonneg_left ((layer_mono c).monotone hj) (by norm_num)⟩

theorem here_bounds (h : Here c X i j v) : (i:ℝ) ≤ time c v ∧ time c v ≤ j :=
  ⟨(time_at c X i).ge.trans (time_mono c (v := siteAt c X i) h.2.1),
    (time_mono c (w := siteAt c X j) h.2.2).trans (time_at _ _ _).le⟩

theorem here_iff : Here c X i j v ↔ Through X v ∧ (i:ℝ) ≤ time c v ∧ time c v ≤ j := by
  refine ⟨fun h => ⟨h.1,here_bounds h⟩,?_⟩
  rintro ⟨hv,h₁,h₂⟩
  exact ⟨hv,(time_le_iff c (v := siteAt c X i)).mp ((time_at _ _ _).le.trans h₁),
    (time_le_iff c (w := siteAt c X j)).mp (h₂.trans (time_at _ _ _).ge)⟩

theorem scale_time (h : d.f = c.f.mul m) (hm : 0 < m) (v : Vertex) :
    (m:ℝ)*time d v = time c v := by
  have := c.layers
  rw [time,time,h,Frame.mul]
  push_cast
  field_simp

theorem scale_space (h : d.f = c.f.mul m) (hm : 0 < m) (v : Vertex) :
    (m:ℝ)*space d v = space c v := by
  have := c.drift
  rw [space,space,h,Frame.mul]
  push_cast
  field_simp

theorem scale_ordinate (h : d.f = c.f.mul m) (hm : 0 < m) (g : Grid) (v : Vertex) :
    (m:ℝ)*ordinate g d v = ordinate g c v := by
  rw [ordinate_eq,ordinate_eq,mul_left_comm,mul_sub,mul_left_comm _ g.speed,
    scale_time h hm,scale_space h hm]

theorem scale_layer (h : d.f = c.f.mul m) (i : ℕ) : Panels.layer d i = Panels.layer c (i*m) := by
  simp [Panels.layer,h,Frame.mul,mul_assoc]

theorem here_scale (h : d.f = c.f.mul m) (hv : Here d X i j v) :
    Here c X (i*m) (j*m) v := ⟨hv.1,by rw [← scale_layer h]; exact hv.2.1,
      by rw [← scale_layer h]; exact hv.2.2⟩

end
end KPZ.Sharp
