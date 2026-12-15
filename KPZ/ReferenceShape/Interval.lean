module

public import KPZ.ReferenceShape.Bulk

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}
open ReferenceSpatial ReferenceCompact

variable {l : ℤ} {D R : ℝ} {w : State}

theorem Band.interval (h : Band D R u m j) (h' : Band D R u m l)
    (hl : (l:ℝ)-j ≤ 2*D^2) :
    Except field (36*exp (-u)) (fun z => ∀ k ∈ Icc j l,
      |Reference.point z 0 m k + quadratic m j| ≤ (30000000*u^2+128*R)*D) := by
  have hd := h.pos
  obtain ⟨T,hs,he,hb⟩ := h.orientation
  obtain ⟨V,ht,hf,hc⟩ := h'.orientation
  obtain ⟨hj,_⟩ := T.toDirection.endpoints
  obtain ⟨_,hm⟩ := V.toDirection.endpoints
  have ha := T.point.and (T.swing_upper.and (V.swing_lower j hj))
  refine (ha.mono (by linarith only [he,hf])).imp ?_
  rintro z ⟨⟨hp,hq⟩,hr,hs'⟩ k hk
  specialize hr k ⟨hk.1,hk.2.trans hm⟩
  specialize hs' k hk
  have hi : |((k-j:ℤ):ℝ)| ≤ 2*D^2 := by
    rw [Int.cast_sub,abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hk.1))]
    exact (sub_le_sub (Int.cast_le.mpr hk.2) le_rfl).trans hl
  have hmul {a : Rate} (ha : |slope a| ≤ (64*R+1088*u)/D) :
      |(k-j:ℤ)*slope a| ≤ (128*R+2176*u)*D := by
    rw [abs_mul]
    apply (mul_le_mul hi ha (abs_nonneg _) (by positivity)).trans
    exact le_of_eq (by field_simp; ring)
  have hu := (abs_le.mp (hmul (h.slope_shift hs 17 (by norm_num)))).2
  have hv := (abs_le.mp (hmul (h'.slope_shift ht (-17) (by norm_num)))).1
  have h₁ := mul_le_mul_of_nonneg_right (le_self_pow₀ h.step (by decide : 2 ≠ 0)) hd.le
  have h₂ := le_mul_of_one_le_left hd.le h.step
  obtain ⟨hx,hy⟩ := abs_le.mp (h.price T.toDirection)
  rw [abs_le]
  constructor
  · linarith only [hx,hp,hb,hc,hs',hv,h₁,h₂,hd]
  linarith only [hy,hq,hb,hr,hu,h₁,h₂,hd]

end
end KPZ.ReferenceShape
