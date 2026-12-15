module

public import KPZ.Later.Rays

@[expose] public section

namespace KPZ.Later

open MeasureTheory Set Filter Penalty Road Local Junction
open scoped Classical
noncomputable section

variable {d c : Setup} {i j k t : ℤ} {ω : Inputs} {n m : ℕ}

def index (d : Setup) (t : ℤ) := t / (4*d.f.layers)

theorem within (d : Setup) (t : ℤ) :
    cut d (index d t) ≤ t ∧ t < cut d (index d t+1) := by
  have := d.layers
  rw [cut_add,show cut d 1 = 4*d.f.layers by simp [cut]]
  exact (Int.ediv_eq_iff_of_pos (show 0 < 4*(d.f.layers:ℤ) by positivity)).mp rfl

def position (d : Setup) (ω : Inputs) (t : ℤ) :=
  (arc d (index d t) (index d t+1)).site ω t

theorem position_eq (ha : cut d j ≤ t) (hb : t ≤ cut d (j+1)) (ω : Inputs) :
    position d ω t = (arc d j (j+1)).site ω t := by
  obtain ⟨hu,hv⟩ := within d t
  have h := (cut_mono d).le_iff_le.mp (hu.trans hb)
  have h' := (cut_mono d).lt_iff_lt.mp (ha.trans_lt hv)
  unfold position
  rcases show index d t = j ∨ index d t = j+1 by omega with he|he
  · rw [he]
  rw [he] at hu ⊢
  rw [le_antisymm hb hu,arc_left d (by omega) (next_falls _) ω,
    arc_right d (by omega) (next_falls _) ω]

def path (d : Setup) : Route where
  site := position d
  measurable t := (arc d (index d t) (index d t+1)).measurable t
  finite t := (arc d (index d t) (index d t+1)).finite t
  steps ω t := by
    obtain ⟨hu,hv⟩ := within d t
    rw [position_eq (t := t+1) (j := index d t) (d := d) (by omega) (by omega),
      position_eq hu hv.le]
    exact Route.steps _ _ _

theorem cut_site (d : Setup) (ω : Inputs) (j : ℤ) :
    (path d).site ω (cut d j) = (ray d j).site ω (cut d j) := by
  change position d ω _ = _
  rw [position_eq (j := j) le_rfl ((cut_mono d).monotone (by omega)),
    arc_left d (by omega) (next_falls _) ω]

theorem confined (d : Setup) (ω : Inputs) (t : ℤ) :
    |(path d).site ω t| ≤ 5*d.f.drift := by
  let j := index d t
  have h : cut d j ≤ t ∧ t < cut d (j+1) := within d t
  have hg : cut d (j+1) = cut d j + 4*d.f.layers := by simp [cut,add_mul]
  have h₁ := abs_le.mp (near d (j := j) (t := t) (by rw [abs_le]; omega) ω)
  have h₂ := abs_le.mp (near d (j := j+1) (t := t) (by rw [abs_le]; omega) ω)
  change |(arc d j (j+1)).site ω t| ≤ _
  rw [abs_le]
  unfold arc
  split
  · simp only [Route.high]; omega
  · simp only [Route.low]; omega

end
end KPZ.Later
