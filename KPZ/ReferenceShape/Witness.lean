module

public import KPZ.ReferenceShape.Optimizer

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}

namespace Tilt

variable (T : Tilt m j)

theorem right_witness :
    Except field (9*T.error) (fun z =>
      ∃ i ∈ Icc (j-m) j, 0 ≤ i ∧
        T.center - 3000003*T.budget ≤ Reference.point z i m j + i*slope (T.shifted (-1))) := by
  refine second (μ := iid (stepLaw (T.shifted 16))) ?_
  refine second (μ := iid (stepLaw (T.shifted 256))) ?_
  have hl := T.right_upper (a := T.shifted 16) (b := T.shifted 17)
    (by simp only [shifted]; ring)
  have hu := T.right_lower (a := T.shifted 256) (b := T.shifted 255)
    (by simp only [shifted]; ring)
  have hf := (T.far 256 (by norm_num)).pull (joint_law _ (T.shifted 16))
  have h := ((T.right_optimizer.and (hl.pull measurePreserving_fst)).pull
    measurePreserving_snd).and (hf.and (hu.pull measurePreserving_fst))
  refine (h.mono (by linarith)).imp ?_
  rintro ⟨x,y,z⟩ ⟨⟨⟨hw,i,hi,hs,he⟩,hx⟩,hb,hy⟩
  refine ⟨i,hi,hs,?_⟩
  have hslope : 2*slope (T.shifted 17) - slope (T.shifted 255) ≤ slope (T.shifted (-1)) := by
    linarith only [(T.rise (-1) 17 (by norm_num)).2,(T.rise 17 255 (by norm_num)).1,T.pos]
  have ht := mul_le_mul_of_nonneg_left hslope (show 0 ≤ (i:ℝ) by exact_mod_cast hs)
  specialize hx i hs
  specialize hy i hs
  dsimp only at hw he hx hb hy ⊢
  have hi' := initial_bound (x,z) hi
  dsimp only at hi'
  linarith only [hw,he,hx,hb,hy,ht,hi',T.budget_nonneg]

theorem left_witness :
    Except field (9*T.error) (fun z =>
      ∃ i ∈ Icc (j-m) j, i ≤ 0 ∧
        T.center - 3000003*T.budget ≤ Reference.point z i m j + i*slope (T.shifted 1)) := by
  refine second (μ := iid (stepLaw (T.shifted (-16)))) ?_
  refine second (μ := iid (stepLaw (T.shifted (-256)))) ?_
  have hl := T.left_upper (a := T.shifted (-16)) (b := T.shifted (-17))
    (by simp only [shifted]; ring)
  have hu := T.left_lower (a := T.shifted (-256)) (b := T.shifted (-255))
    (by simp only [shifted]; ring)
  have hf := (T.far (-256) (by norm_num)).pull (joint_law _ (T.shifted (-16)))
  have h := ((T.left_optimizer.and (hl.pull measurePreserving_fst)).pull
    measurePreserving_snd).and (hf.and (hu.pull measurePreserving_fst))
  refine (h.mono (by linarith)).imp ?_
  rintro ⟨x,y,z⟩ ⟨⟨⟨hw,i,hi,hs,he⟩,hx⟩,hb,hy⟩
  refine ⟨i,hi,hs,?_⟩
  have hslope : slope (T.shifted 1) ≤ 2*slope (T.shifted (-17)) - slope (T.shifted (-255)) := by
    linarith only [(T.rise (-17) 1 (by norm_num)).2,(T.rise (-255) (-17) (by norm_num)).1,T.pos]
  have ht := mul_le_mul_of_nonpos_left hslope (show (i:ℝ) ≤ 0 by exact_mod_cast hs)
  specialize hx i hs
  specialize hy i hs
  dsimp only at hw he hx hb hy ⊢
  have hi' := initial_bound (x,z) hi
  dsimp only at hi'
  linarith only [hw,he,hx,hb,hy,ht,hi',T.budget_nonneg]

end Tilt

end
end KPZ.ReferenceShape
