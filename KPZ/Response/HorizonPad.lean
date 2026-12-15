module

public import KPZ.Response.HorizonCost

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

open Coarse

variable {d : ComparisonData} {S : Set ℝ} {y : Input} {D l k : ℕ}
    {c : Center} {N : ℝ≥0} {a b M : ℝ} {x i : ℤ} {w p : List Move}

theorem Horizon.integer (h : Horizon d S y D l c N) (m : ℤ) : (m:ℝ) ∈ S :=
  by simpa using h.rationals (m:ℚ)

theorem Horizon.padded (h : Horizon d S y D l c N)
    (hw : Candidate S y l c N x w) (ht : (N:ℝ)+2 ≤ dyad k) :
    ∃ a b v, InWindow S k a b ∧ Segment (read y a b) x v ∧
      Part y a (-c.2) (N-c.2) b x v x w ∧
      -earned a b v ≤ -earned (-c.2) (N-c.2) w + 2*speed := by
  let a : ℝ := ⌊-c.2⌋
  let b : ℝ := ⌈(N:ℝ)-c.2⌉
  have h₁ : a ≤ -c.2 := Int.floor_le _
  have h₂ : -c.2 < a+1 := Int.lt_floor_add_one _
  have h₃ : (N:ℝ)-c.2 ≤ b := Int.le_ceil _
  have h₄ : b < (N:ℝ)-c.2+1 := Int.ceil_lt_add_one _
  have h₅ : -c.2 ≤ (N:ℝ)-c.2 := by linarith only [N.coe_nonneg]
  have ha : a ∈ S := h.integer _
  have hb : b ∈ S := h.integer _
  have hu := horizons_subset S c N ha
  have hv := horizons_subset S c N hb
  have hs := horizons_start S c N
  have hf := horizons_stop S c N
  obtain ⟨s,hp,he,hs'⟩ := ordinary_wait h.sampled hu hs h₁ x
  obtain ⟨t,hq,he',ht'⟩ := ordinary_wait h.sampled hf hv h₃ (endpoint x w)
  have h₆ := h.sampled.concat hu hs hf h₁ h₅ hp
    (show Segment (read y (-c.2) (N-c.2)) (endpoint x s) w by rw [he]; exact hw.path)
  have h₇ := h.sampled.concat hu hf hv (h₁.trans h₅) h₃ h₆
    (show Segment (read y (N-c.2) b) (endpoint x (s++w)) t by rwa [endpoint_append,he])
  refine ⟨a,b,s++w++t,
    ⟨ha,hb,by linarith only [ht,h₂,h.after,(dyad l).coe_nonneg],h₁.trans (h₅.trans h₃),
      by linarith only [ht,h₄,h.before,(dyad l).coe_nonneg]⟩,
    h₇,⟨s,t,rfl,hp,he,hw.path,hq⟩,?_⟩
  rw [earned_append a (N-c.2) b,earned_append a (-c.2) (N-c.2)]
  linarith only [hs',ht',mul_lt_mul_of_pos_left h₂ speed_pos,
    mul_lt_mul_of_pos_left h₄ speed_pos]

theorem Horizon.initial_cost (h : Horizon d S y D l c N)
    (hw : Candidate S y l c N x w) (hk : k < D) (hl : l ≤ k)
    (ht : (N:ℝ)+2 ≤ dyad k) (hM : 0 ≤ M) (hx : NearZero (dyad k) M x) :
    -earned (-c.2) (N-c.2) w ≤ (1+2*speed+surcharge*d.uniform k l M)*beta (dyad k) := by
  let a : ℝ := ⌈-c.2⌉
  let b : ℝ := ⌊(N:ℝ)-c.2⌋
  have h₁ : -c.2 ≤ a := Int.le_ceil _
  have h₂ : a < -c.2+1 := Int.ceil_lt_add_one _
  have h₃ : b ≤ (N:ℝ)-c.2 := Int.floor_le _
  have h₄ : (N:ℝ)-c.2 < b+1 := Int.lt_floor_add_one _
  have h₀ : 1 ≤ (dyad l:ℝ) := by exact_mod_cast dyad_ge l
  have h₅ : a < b := by linarith only [h₂,h₄,h.before,h.after,h₀]
  have ha : a ∈ S := h.integer _
  have hb : b ∈ S := h.integer _
  have hu := horizons_subset S c N ha
  have hv := horizons_subset S c N hb
  have hs := horizons_start S c N
  have hf := horizons_stop S c N
  obtain ⟨s,hp,he,hs'⟩ := ordinary_wait h.sampled hs hu h₁ x
  obtain ⟨t,hq,he',ht'⟩ := ordinary_wait h.sampled hv hf h₃ x
  obtain ⟨p,hp',he'',_⟩ := ordinary_wait h.toSampled ha hb h₅.le x
  have hag : InWindow S k a b := ⟨ha,hb,by linarith only [ht,h₁,h.after,h₀],h₅.le,
    by linarith only [ht,h₃,h.before,h₀]⟩
  obtain ⟨v,hh,he''',hc⟩ := h.route hk hag h₅ hM hx hx
    (by simpa using (show 0 ≤ (b-a)/4 by linarith only [h₅])) hp' he''
  have h₆ := h.sampled.concat hs hu hv h₁ h₅.le hp
    (show Segment (read y a b) (endpoint x s) v by rwa [he])
  have h₇ := h.sampled.concat hs hv hf (h₁.trans h₅.le) h₃ h₆
    (show Segment (read y b (N-c.2)) (endpoint x (s++v)) t by rwa [endpoint_append,he,he'''])
  have h₈ := hw.upper h₇
  rw [earned_append (-c.2) b (N-c.2),earned_append (-c.2) a b] at h₈
  rw [sub_self,cone_half.bill_zero] at hc
  linarith only [h₈,hs',ht',hc,mul_lt_mul_of_pos_left h₂ speed_pos,
    mul_lt_mul_of_pos_left h₄ speed_pos,beta_mono (dyad_pos _) (dyad_mono hl),
    mul_le_mul_of_nonneg_left (beta_one_le (dyad k)) speed_pos.le]

theorem part_visits (h : Part y a (-c.2) (N-c.2) b x p x w)
    (hz : visits x w i) : visits x p i := by
  obtain ⟨s,t,rfl,_,he,_⟩ := h
  obtain ⟨u,v,rfl,rfl⟩ := hz
  exact ⟨s++u,v++t,by simp only [List.append_assoc],by rw [endpoint_append,he]⟩

theorem transport_site (hl : l ≤ k) (hx : NearZero (dyad l) 1 x) : NearZero (dyad k) 1 x :=
  hx.trans (mul_le_mul_of_nonneg_left (spatialWidth_mono (dyad_pos _) (dyad_mono hl)) zero_le_one)

theorem Horizon.initial_range {F : ℝ} (h : Horizon d S y D l c N)
    (hw : Candidate S y l c N x w) (hk : k < D) (hl : l ≤ k)
    (ht : (N:ℝ)+2 ≤ dyad k) (hf : Confinement d surcharge F) :
    Boxed (dyad k) (F*(1+1+(1+4*speed)+(d.level k l)^d.p)) x w := by
  obtain ⟨a,b,p,ha,hp,h₁,h₂⟩ := h.padded hw ht
  obtain ⟨z,hz,hz'⟩ := whole_anchor hw
  have hs := speed_pos
  refine part_boxed h₁ (hf h.toTested hk ha hp (by positivity) zero_le_one ?_
    ⟨z,part_visits h₁ hz,transport_site hl hz'⟩)
  intro M hM hm
  have h₃ := h.initial_cost hw hk hl ht hM hm.start
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left (beta_one_le (dyad k)) speed_pos.le]

end Shell

end Coordinates

end Response

end
end KPZ
