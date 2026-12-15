module

public import KPZ.ReferenceShape.Point
public import KPZ.ReferenceCompact.Stationary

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

theorem stationary_lower (hj : j ∈ Icc 0 (m:ℤ)) (hl : l ∈ Icc 0 (m:ℤ)) (hk : k ∈ Icc j l)
    (hi : i ∈ Icc (l-m) l) (hs : i ≤ 0)
    (he : Reference.height m w l = walk i w.1 + Reference.point w.2 i m l) :
    Reference.height m w k - Reference.height m w j ≤
      Reference.point w.2 0 m k - Reference.point w.2 0 m j := by
  have hm : k ∈ Icc 0 (m:ℤ) := ⟨hj.1.trans hk.1,hk.2.trans hl.2⟩
  obtain ⟨p,hp,ht⟩ := initial_max m w k
  rcases le_total p 0 with ha|ha
  · linarith only [stationary_compare hm hj hp (Or.inr ⟨ha,hk.1⟩) ht]
  linarith only [stationary_compare hm hl hp (Or.inl ⟨ha,hk.2⟩) ht,
    stationary_compare hl hj hi (Or.inr ⟨hs,hk.1.trans hk.2⟩) he]

theorem sliced (w : State) (m : ℕ) (j k : ℤ) :
    walk (k-j) (slice m j w).1 = Reference.height m w k - Reference.height m w j := by
  have h := future_height w m j 0 (k-j)
  rw [sub_add_cancel,ascend] at h
  change Reference.height m w k =
    walk (k-j) (slice m j w).1 + 0 + Reference.height m w j at h
  linarith only [h]

namespace Tilt

variable (T : Tilt m j)

theorem swing_upper :
    Except field (6*T.error) (fun z => ∀ k ∈ Icc j (m:ℤ),
      Reference.point z 0 m k - Reference.point z 0 m j ≤
      (k-j:ℤ)*slope (T.shifted 17) + T.budget) := by
  have hr := T.right_upper (a := T.shifted 16) (b := T.shifted 17)
    (by simp only [shifted]; ring)
  have h := T.right_start.and (hr.pull (measurePreserving_fst.comp (slice_law _ m j)))
  refine second (μ := iid (stepLaw (T.shifted 16))) ((h.mono (by linarith)).imp ?_)
  rintro w ⟨⟨i,hi,hs,he⟩,hw⟩ k hk
  obtain ⟨ha,hb⟩ := T.toDirection.endpoints
  have ht := stationary_compare ⟨ha,hb⟩ ⟨ha.trans hk.1,hk.2⟩ hi (Or.inl ⟨hs,hk.1⟩) he
  specialize hw (k-j) (sub_nonneg.mpr hk.1)
  simp only [Function.comp_apply,sliced] at hw
  linarith only [hw,ht]

theorem swing_lower (i : ℤ) (hi : 0 ≤ i) :
    Except field (6*T.error) (fun z => ∀ k ∈ Icc i j,
      (k-i:ℤ)*slope (T.shifted (-17)) - T.budget ≤
      Reference.point z 0 m k - Reference.point z 0 m i) := by
  have hl := T.right_lower (a := T.shifted (-16)) (b := T.shifted (-17))
    (by simp only [shifted]; ring)
  have h := T.left_start.and (hl.pull (measurePreserving_fst.comp (slice_law _ m i)))
  refine second (μ := iid (stepLaw (T.shifted (-16)))) ((h.mono (by linarith)).imp ?_)
  rintro w ⟨⟨p,hp,hs,he⟩,hw⟩ k hk
  obtain ⟨ha,hb⟩ := T.toDirection.endpoints
  have ht := stationary_lower ⟨hi,(hk.1.trans hk.2).trans hb⟩ ⟨ha,hb⟩ hk hp hs he
  specialize hw (k-i) (sub_nonneg.mpr hk.1)
  simp only [Function.comp_apply,sliced] at hw
  exact hw.trans ht

end Tilt

end
end KPZ.ReferenceShape
