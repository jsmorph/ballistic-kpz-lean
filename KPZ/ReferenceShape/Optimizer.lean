module

public import KPZ.ReferenceShape.Trial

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

theorem right_optimizer :
    Except (process (T.shifted 16)) (5*T.error) (fun w =>
      T.center + 64*T.budget ≤ Reference.height m w j ∧
      ∃ i ∈ Icc (j-m) j, 0 ≤ i ∧
        Reference.height m w j = walk i w.1 + Reference.point w.2 i m j) := by
  refine second (μ := iid (stepLaw T.rate)) ?_
  have hl := T.low.pull (joint_law T.rate (T.shifted 16))
  have hw := T.left_lower (a := T.rate) (b := T.shifted 1)
    (by simp only [shifted]; ring)
  have hv := T.left_upper (a := T.shifted 16) (b := T.shifted 15)
    (by simp only [shifted]; ring)
  have h := (T.right_forced.and hl).and ((hw.pull measurePreserving_fst).and
    (hv.pull (measurePreserving_fst.comp measurePreserving_snd)))
  refine (h.mono (by linarith)).imp ?_
  rintro ⟨x,y,z⟩ ⟨⟨hf,hb⟩,hw',hv'⟩
  have hh := hf hb
  obtain ⟨i,hi,he⟩ := initial_max m (y,z) j
  refine ⟨hh,i,hi,?_,he⟩
  by_contra! hn
  have hs := (T.rise 1 15 (by norm_num)).1
  have ht := mul_le_mul_of_nonpos_left
    (show slope (T.shifted 1) ≤ slope (T.shifted 15) by linarith only [hs,T.pos])
    (show (i:ℝ) ≤ 0 by exact_mod_cast hn.le)
  specialize hv' i hn.le
  specialize hw' i hn.le
  dsimp only [Function.comp_apply] at hv' hw' he hh hb
  linarith only [ht,hh,hb,he,hw',hv',initial_bound (x,z) hi,T.budget_nonneg]

theorem right_start :
    Except (process (T.shifted 16)) (5*T.error) (fun w =>
      ∃ i ∈ Icc (j-m) j, 0 ≤ i ∧
        Reference.height m w j = walk i w.1 + Reference.point w.2 i m j) :=
  T.right_optimizer.imp fun _ h => h.2

theorem left_optimizer :
    Except (process (T.shifted (-16))) (5*T.error) (fun w =>
      T.center + 64*T.budget ≤ Reference.height m w j ∧
      ∃ i ∈ Icc (j-m) j, i ≤ 0 ∧
        Reference.height m w j = walk i w.1 + Reference.point w.2 i m j) := by
  refine second (μ := iid (stepLaw T.rate)) ?_
  have hl := T.low.pull (joint_law T.rate (T.shifted (-16)))
  have hw := T.right_lower (a := T.rate) (b := T.shifted (-1))
    (by simp only [shifted]; ring)
  have hv := T.right_upper (a := T.shifted (-16)) (b := T.shifted (-15))
    (by simp only [shifted]; ring)
  have h := (T.left_forced.and hl).and ((hw.pull measurePreserving_fst).and
    (hv.pull (measurePreserving_fst.comp measurePreserving_snd)))
  refine (h.mono (by linarith)).imp ?_
  rintro ⟨x,y,z⟩ ⟨⟨hf,hb⟩,hw',hv'⟩
  have hh := hf hb
  obtain ⟨i,hi,he⟩ := initial_max m (y,z) j
  refine ⟨hh,i,hi,?_,he⟩
  by_contra! hn
  have hs := (T.rise (-15) (-1) (by norm_num)).1
  have ht := mul_le_mul_of_nonneg_left
    (show slope (T.shifted (-15)) ≤ slope (T.shifted (-1)) by linarith only [hs,T.pos])
    (show 0 ≤ (i:ℝ) by exact_mod_cast hn.le)
  specialize hv' i hn.le
  specialize hw' i hn.le
  dsimp only [Function.comp_apply] at hv' hw' he hh hb
  linarith only [ht,hh,hb,he,hw',hv',initial_bound (x,z) hi,T.budget_nonneg]

theorem left_start :
    Except (process (T.shifted (-16))) (5*T.error) (fun w =>
      ∃ i ∈ Icc (j-m) j, i ≤ 0 ∧
        Reference.height m w j = walk i w.1 + Reference.point w.2 i m j) :=
  T.left_optimizer.imp fun _ h => h.2

end Tilt

end
end KPZ.ReferenceShape
