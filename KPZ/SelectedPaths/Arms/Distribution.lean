module

public import KPZ.SelectedPaths.Arms.Uniform

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Hull Lower Sharp

noncomputable section

open Panels

open ProbabilityTheory

variable {g : Grid} {c : Setup} {i k : ℤ} {A : ℝ}

def atOrigin (c : Setup) (p : Phases g × Triple) := X c p.1 p.2

theorem origin_measurable (hg : FrameAt g c) (hp : Passable g c) :
    Measurable (atOrigin (g := g) c) :=
  measurable_from_prod_countable_right (fun p => X_measurable hg hp p)

def readPair (g : Grid) (c : Setup) (i k : ℤ) : Sample g → Phases g × Triple :=
  Prod.map (offsets g i k) (split i (i+1) ∘ Road.shift (place g c i k))

theorem readPair_law (g : Grid) (c : Setup) (i k : ℤ) :
    MeasurePreserving (readPair g c i k) (law g c.Λ) ((pairLaw g).prod (privateLaw c.Λ)) :=
  (offsets_law g i k).prod
    ((split_law c.Λ (show i ≠ i+1 by omega)).comp (shift_law c.Λ (place g c i k)))

theorem crossing_eq (hg : FrameAt g c) (i k : ℤ) :
    crossing (g := g) c i k = atOrigin c ∘ readPair g c i k :=
  funext fun ξ => costAt_eq hg i k _ ξ.2

theorem crossing_measurable (hg : FrameAt g c) (hp : Passable g c) (i k : ℤ) :
    Measurable (crossing (g := g) c i k) := by
  rw [crossing_eq hg]
  exact (origin_measurable hg hp).comp (readPair_law g c i k).measurable

theorem crossing_law (hg : FrameAt g c) (hp : Passable g c) (i k : ℤ) :
    IdentDistrib (crossing (g := g) c i k) (atOrigin c) (law g c.Λ)
      ((pairLaw g).prod (privateLaw c.Λ)) := by
  have hs := readPair_law g c i k
  have hm := origin_measurable hg hp
  refine ⟨(crossing_measurable hg hp i k).aemeasurable,hm.aemeasurable,?_⟩
  rw [crossing_eq hg,← hs.map_eq,Measure.map_map hm hs.measurable]

theorem common_law (hg : FrameAt g c) (hp : Passable g c) (i j k l : ℤ) :
    IdentDistrib (crossing c i k) (crossing c j l) (law g c.Λ) (law g c.Λ) :=
  (crossing_law hg hp i k).trans (crossing_law hg hp j l).symm

theorem crossing_integral (hg : FrameAt g c) (hp : Passable g c) (i k : ℤ)
    {f : ℝ → ℝ} (hf : Measurable f)
    (hi : ∀ p : Phases g, Integrable (f ∘ X c p) (privateLaw c.Λ)) :
    Integrable (f ∘ crossing c i k) (law g c.Λ) ∧
    (∫ ξ, f (crossing c i k ξ) ∂law g c.Λ) =
      (∑ p : Phases g, ∫ ξ, f (X c p ξ) ∂privateLaw c.Λ) / Fintype.card (Phases g) := by
  have h := (crossing_law hg hp i k).comp hf
  have ht := (integrable_prod_iff h.symm.aestronglyMeasurable_fst).mpr
    ⟨ae_of_all _ hi, Integrable.of_finite⟩
  refine ⟨h.integrable_iff.mpr ht,h.integral_eq.trans ?_⟩
  rw [integral_prod _ ht, integral_fintype ht.integral_prod_left,Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pair_mass,smul_eq_mul,one_div,mul_comm,← div_eq_mul_inv]
  rfl

theorem crossing_negative (hg : FrameAt g c) (hp : Passable g c) (i k : ℤ) :
    Integrable (fun ξ => max 0 (-crossing c i k ξ)) (law g c.Λ) ∧
    ∫ ξ, max 0 (-crossing c i k ξ) ∂law g c.Λ ≤ 208000000 := by
  obtain ⟨hi,he⟩ := crossing_integral hg hp i k
    (show Measurable (fun x : ℝ => max 0 (-x)) by fun_prop)
    (fun p => (fixed_negative hg hp p).1)
  refine ⟨hi,he.le.trans ((div_le_iff₀ (phases_pos g)).mpr ?_)⟩
  apply (Finset.sum_le_card_nsmul _ _ _ fun p _ => (fixed_negative hg hp p).2).trans_eq
  rw [Finset.card_univ,nsmul_eq_mul,mul_comm]

theorem clip_integral (hg : FrameAt g c) (hp : Passable g c) (i k : ℤ) (ha : 0 ≤ A) :
    Integrable (fun ξ => max (-A) (min (crossing c i k ξ) A)) (law g c.Λ) ∧
    (∫ ξ, max (-A) (min (crossing c i k ξ) A) ∂law g c.Λ) = clipMean g c A := by
  apply crossing_integral hg hp i k
    (show Measurable (fun x : ℝ => max (-A) (min x A)) by fun_prop)
  intro p
  apply Integrable.of_bound (measurable_const.max
    ((X_measurable hg hp p).min measurable_const)).aestronglyMeasurable A
  refine ae_of_all _ fun ξ => ?_
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left _ _,max_le ((neg_nonpos.mpr ha).trans ha) (min_le_right _ _)⟩

end
end KPZ.SelectedPaths.Arms
