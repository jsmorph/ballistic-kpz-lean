module

public import KPZ.Road.Sort
public import KPZ.Junction.Crossing

@[expose] public section

namespace KPZ.Later

open MeasureTheory Set Filter Penalty Road Local Junction
open scoped Classical
noncomputable section

variable {d c : Setup} {i j k t : ℤ} {ω : Inputs} {n m : ℕ}

def cut (d : Setup) (j : ℤ) := j*(4*d.f.layers)

def falls (j : ℤ) := decide (j%2 = 0)

def ray (d : Setup) (j : ℤ) := d.track (falls j) (4*j,0)

def arc (d : Setup) (j k : ℤ) : Route :=
  if falls j then (ray d j).high (ray d k) else (ray d j).low (ray d k)

theorem cut_eq (d : Setup) (j : ℤ) : cut d j = 4*j*d.f.layers := by unfold cut; ring

theorem cut_add (d : Setup) (j k : ℤ) : cut d (j+k) = cut d j + cut d k := by
  simp only [cut,add_mul]

theorem cut_mono (d : Setup) : StrictMono (cut d) := by
  have := d.layers
  exact fun _ _ h => mul_lt_mul_of_pos_right h (by positivity)

theorem next_falls (j : ℤ) : falls (j+1) = !(falls j) := by
  apply Bool.eq_iff_iff.mpr
  simp [falls]
  omega

theorem arc_left (d : Setup) (h : j < k) (he : falls k = !(falls j)) (ω : Inputs) :
    (arc d j k).site ω (cut d j) = (ray d j).site ω (cut d j) := by
  unfold arc ray
  rw [he,cut_eq]
  cases falls j
  · exact min_eq_left (d.crossing_start (4*j,0) (4*k,0) ω (by simp [axis]; omega))
  · exact max_eq_left (d.crossing_start (4*k,0) (4*j,0) ω (by simp [axis]; omega))

theorem arc_right (d : Setup) (h : j < k) (he : falls k = !(falls j)) (ω : Inputs) :
    (arc d j k).site ω (cut d k) = (ray d k).site ω (cut d k) := by
  unfold arc ray
  rw [he,cut_eq]
  cases falls j
  · exact min_eq_right (d.crossing_end (4*j,0) (4*k,0) ω (by simp [axis]; omega))
  · exact max_eq_right (d.crossing_end (4*k,0) (4*j,0) ω (by simp [axis]; omega))

theorem follows (d : Setup) (j t : ℤ) (ω : Inputs) :
    |((ray d j).site ω t:ℝ) - (if falls j then -d.f.slope else d.f.slope) *
      ((t:ℝ) - cut d j)| ≤ d.f.drift := by
  have h := ((d.label (falls j)).tracks (d.base (4*j,0)) ω t).trans d.scale.radius
  unfold ray Setup.track
  rw [cut_eq]
  cases he : falls j <;> simp_all only [Setup.label,Setup.base,Label.frame,Frame.line,
    Frame.flip,Bool.false_eq_true,ite_false,ite_true,zero_mul,Int.cast_zero,add_zero]

theorem near (d : Setup) (h : |t - cut d j| ≤ 4*d.f.layers) (ω : Inputs) :
    |(ray d j).site ω t| ≤ 5*d.f.drift := by
  have ht : |(t:ℝ) - cut d j| ≤ 4*d.f.layers := by
    rw [← Int.cast_sub,← Int.cast_abs]
    exact_mod_cast h
  have hb : |(if falls j then -d.f.slope else d.f.slope) * ((t:ℝ) - cut d j)| ≤
      4*d.f.drift := by
    rw [abs_mul,show |if falls j then -d.f.slope else d.f.slope| = d.f.slope by
      split <;> simp [abs_of_nonneg d.scale.speed]]
    nlinarith only [mul_le_mul_of_nonneg_left ht d.scale.speed,d.scale.winds]
  have hn := abs_le.mp hb
  have hq := abs_le.mp (follows d j t ω)
  have hu : |((ray d j).site ω t:ℝ)| ≤ 5*d.f.drift := by rw [abs_le]; constructor <;> linarith
  exact_mod_cast hu

theorem ray_budget (d : Setup) (j t : ℤ) (n : ℕ) :
    (ray d j).budget d.Λ t (n*d.f.layers) ≤ n*d.β := by
  unfold ray Setup.track Label.route
  rw [← (d.label (falls j)).layers,Rule.atPoint_budget _ _ d.valid]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  cases falls j
  · exact d.mean
  · exact (d.r.mean_flip d.Λ).le.trans d.mean

theorem arc_budget (d : Setup) (j k t : ℤ) (n : ℕ) :
    (arc d j k).budget d.Λ t (n*d.f.layers) ≤ 2*n*d.β := by
  have h := add_le_add (ray_budget d j t n) (ray_budget d k t n)
  rw [← two_mul,← mul_assoc] at h
  unfold arc
  split
  · exact (Route.high_budget _ _ d.valid _ _).trans h
  · exact (Route.low_budget _ _ d.valid _ _).trans h

end
end KPZ.Later
