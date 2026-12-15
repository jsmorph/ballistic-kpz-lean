module

public import KPZ.Response.ShellLower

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

open Comparison.Motion

variable {d : ComparisonData} {S : Set ℝ} {y : Input} {D l k : ℕ}
    {a b A B H L M x : ℝ} {i j : ℤ} {w : List Move}

theorem radial (hl : Radial (1/2) L) (hL : 1 ≤ L) (hH : 0 ≤ H)
    (hx : bill (1/2) (2*dyad k) x ≤ H*beta (dyad k)) :
    |x| ≤ 2*L*(1+H)*spatialWidth (dyad k) := by
  let t := 2*dyad k
  have ht : dyad k ≤ t := le_mul_of_one_le_left (by positivity) (by norm_num)
  have ht' := (dyad_pos _).trans_le ht
  have hb := hx.trans (mul_le_mul_of_nonneg_left (beta_mono (dyad_pos _) ht) hH)
  have h₁ := hl.bound hL ((dyad_ge k).trans ht) (le_refl (1:ℝ)) zero_lt_one
    (D := H) (z := x) (by simpa [t] using hb)
  rw [one_rpow,mul_one] at h₁
  have hw := width_double (dyad_pos k) ht' (by simp [t])
  exact h₁.trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring))

theorem farthest (hk : ℕ) (i : ℤ) (w : List Move) :
    ∃ j, visits i w j ∧ Boxed (dyad hk) (|(j:ℝ)|/spatialWidth (dyad hk)) i w := by
  obtain ⟨j,hj,hw⟩ := visits.farthest i w
  refine ⟨j,hj,?_⟩
  intro z hz
  rw [NearZero,div_mul_cancel₀ _ (spatialWidth_pos (dyad_pos _)).ne']
  simpa using (Nat.cast_le (α := ℝ)).mpr (hw z hz)

theorem Tested.excursion (h : Tested d S y D l) (hε : d.ε ≤ 1/2)
    (hl : Radial (1/2) L) (hL : 1 ≤ L) (hk : k < D) (ha : InWindow S k a b)
    (hw : Segment (read y a b) i w) (hA : 0 ≤ A) (hcost : -earned a b w ≤ A*beta (dyad k))
    (hi : NearZero (dyad k) B i ∨ NearZero (dyad k) B (endpoint i w))
    (hM : 0 ≤ M) (hm : Boxed (dyad k) M i w) (hj : visits i w j) :
    |(j:ℝ)|/spatialWidth (dyad k) ≤ B + 2*L*(1+2*A+4*d.uniform k l M) := by
  obtain ⟨u,v,rfl,rfl⟩ := hj
  obtain ⟨c,hc,hac,hcb,hu,hv⟩ := h.cut ha.left ha.right ha.time hw
  obtain ⟨h₁,h₂⟩ := pieces hm
  have h₃ := h.full hk (ha.sub ha.left hc le_rfl hac hcb) hu hM h₁
  have h₄ := h.full hk (ha.sub hc ha.right hac hcb le_rfl) hv hM h₂
  have h₅ := cone_half.bill_nonneg (by positivity : 0 ≤ 2*(dyad k:ℝ)) ((endpoint i u:ℝ)-i)
  have h₆ := cone_half.bill_nonneg (by positivity : 0 ≤ 2*(dyad k:ℝ))
    ((endpoint (endpoint i u) v:ℝ)-endpoint i u)
  have h₇ := d.uniform_pos k l hM
  have hp : 0 ≤ 2*A+4*d.uniform k l M := by positivity
  have hw' := spatialWidth_pos (dyad_pos k)
  rw [earned_append a c b] at hcost
  rw [div_le_iff₀ hw']
  rcases hi with hi|hi
  · have hd := radial (k := k) (x := (endpoint i u:ℝ)-i) hl hL hp
      (by linarith only [h₃,h₄,h₆,hcost,mul_le_mul_of_nonneg_right hε h₅,
        mul_le_mul_of_nonneg_right hε h₆])
    unfold NearZero at hi
    linarith only [hd,hi,abs_sub_abs_le_abs_sub (endpoint i u:ℝ) i]
  rw [NearZero,endpoint_append] at hi
  have hd := radial (k := k) (x := (endpoint (endpoint i u) v:ℝ)-endpoint i u) hl hL hp
    (by linarith only [h₃,h₄,h₅,hcost,mul_le_mul_of_nonneg_right hε h₅,
      mul_le_mul_of_nonneg_right hε h₆])
  rw [abs_sub_comm] at hd
  linarith only [hd,hi,abs_sub_abs_le_abs_sub (endpoint i u:ℝ) (endpoint (endpoint i u) v)]

theorem Tested.anchored (h : Tested d S y D l) (hε : d.ε ≤ 1/2)
    (hl : Radial (1/2) L) (hL : 1 ≤ L) (hk : k < D) (ha : InWindow S k a b)
    (hw : Segment (read y a b) i w) (hA : 0 ≤ A) (hcost : -earned a b w ≤ A*beta (dyad k))
    (hi : ∃ z, visits i w z ∧ NearZero (dyad k) B z)
    (hM : 0 ≤ M) (hm : Boxed (dyad k) M i w) (hj : visits i w j) :
    |(j:ℝ)|/spatialWidth (dyad k) ≤ B + 2*L*(1+2*A+6*d.uniform k l M) := by
  obtain ⟨z,⟨u,v,rfl,rfl⟩,hz⟩ := hi
  obtain ⟨c,hc,hac,hcb,hu,hv⟩ := h.cut ha.left ha.right ha.time hw
  obtain ⟨h₁,h₂⟩ := pieces hm
  have hf := ha.sub ha.left hc le_rfl hac hcb
  have hg := ha.sub hc ha.right hac hcb le_rfl
  have h₃ : 1 ≤ 2*(dyad k:ℝ) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast dyad_ge k)
  have h₄ := h.earned_le hk hf hu hM h₁ h₃ hf.span
  have h₅ := h.earned_le hk hg hv hM h₂ h₃ hg.span
  rw [d.error_full] at h₄ h₅
  have hp := add_nonneg hA (d.uniform_pos k l hM).le
  rw [earned_append a c b] at hcost
  rcases hj.append with hj|hj
  · refine (h.excursion hε hl hL hk hf hu hp ?_ (.inr hz) hM h₁ hj).trans_eq (by ring)
    linarith only [hcost,h₅]
  refine (h.excursion hε hl hL hk hg hv hp ?_ (.inl hz) hM h₂ hj).trans_eq (by ring)
  linarith only [hcost,h₄]

end Shell

end Coordinates

end Response

end
end KPZ
