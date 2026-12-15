module

public import KPZ.Later.Budget
public import KPZ.Access.Hit

@[expose] public section

namespace KPZ.Later

open MeasureTheory Set Filter Penalty Road Local Junction
open scoped Classical
noncomputable section

variable {d c : Setup} {i j k t : ℤ} {ω : Inputs} {n m : ℕ}
open Access
variable {H : ℤ} {g T : ℕ}

def endpoint (d : Setup) (j : ℤ) (ω : Inputs) :=
  Vertex.site (cut d j) ((ray d j).site ω (cut d j))

theorem endpoint_meas (d : Setup) (j : ℤ) : Measurable (endpoint d j) :=
  (measurable_of_countable (Vertex.site (cut d j))).comp ((ray d j).measurable _)

def ends (d : Setup) (j k : ℤ) : Ends :=
  ⟨endpoint d j,endpoint d k,endpoint_meas d j,endpoint_meas d k⟩

def interior (d : Setup) (j k H : ℤ) : Set Point :=
  {p | cut d j + H*d.f.layers ≤ p.1 ∧ p.1 + H*d.f.layers ≤ cut d k ∧
    (2-H)*d.f.drift ≤ p.2}

theorem endpoint_uses (d : Setup) (j : ℤ) :
    Uses (box d.f (cut d j,0) 100) (endpoint d j) := by
  have he : d.base (4*j,0) = (cut d j,0) := by simp [Setup.base,cut_eq]
  intro ω η h
  unfold endpoint ray Setup.track
  rw [he]
  exact congrArg _ (((d.label (falls j)).mark_site d.scale (cut d j,0)).1 ω η h)

theorem fixed (d : Setup) (j k : ℤ) (h : 100 < H) :
    (ends d j k).Fixed (interior d j k H) := by
  have hh : 100*(d.f.layers:ℤ) < H*d.f.layers :=
    mul_lt_mul_of_pos_right h (Int.natCast_pos.mpr d.layers)
  constructor
  · apply (endpoint_uses d j).mono
    rintro x ⟨hx,_⟩ ⟨ht,_⟩
    norm_num [abs_le] at hx
    omega
  · apply (endpoint_uses d k).mono
    rintro x ⟨hx,_⟩ ⟨_,ht,_⟩
    norm_num [abs_le] at hx
    omega

theorem arc_below (d : Setup) (hj : falls j = true) (hk : falls k = false)
    (hl : cut d j + H*d.f.layers ≤ t) (hr : t + H*d.f.layers ≤ cut d k) (ω : Inputs) :
    (arc d j k).site ω t < (2-H)*d.f.drift := by
  have h₁ := (abs_le.mp (follows d j t ω)).2
  have h₂ := (abs_le.mp (follows d k t ω)).2
  rw [ite_eq_left hj] at h₁
  rw [ite_eq_right (by simp [hk])] at h₂
  have hl' : (cut d j:ℝ)+H*d.f.layers ≤ t := by exact_mod_cast hl
  have hr' : (t:ℝ)+H*d.f.layers ≤ cut d k := by exact_mod_cast hr
  have ha := mul_le_mul_of_nonneg_left hl' d.scale.speed
  have hb := mul_le_mul_of_nonneg_left hr' d.scale.speed
  have hc := congrArg (fun r : ℝ => H*r) d.scale.winds
  have hp : (0:ℝ) < d.f.drift := Int.cast_pos.mpr d.drift
  rw [arc,ite_eq_left hj]
  change max _ _ < _
  apply max_lt
  · have h : ((ray d j).site ω t:ℝ) < (2-H)*d.f.drift := by linarith only [h₁,ha,hc,hp]
    exact_mod_cast h
  · have h : ((ray d k).site ω t:ℝ) < (2-H)*d.f.drift := by linarith only [h₂,hb,hc,hp]
    exact_mod_cast h

theorem outside (d : Setup) (hj : falls j = true) (hk : falls k = false)
    {v : Vertex} (hv : Through ((arc d j k).site ω) v) :
    cell v ∉ interior d j k H := by
  rintro ⟨hl,hr,ha⟩
  have hb := arc_below d hj hk hl hr ω
  cases v <;> simp only [Through,cell] at hv ha hb <;> omega

end
end KPZ.Later
