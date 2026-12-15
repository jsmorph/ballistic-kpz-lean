module

public import KPZ.SelectedPaths.Arms.Theorem

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Hull Lower Sharp

noncomputable section

open Panels

open ProbabilityTheory

variable {g : Grid} {c : Setup} {i k : ℤ}

def costAt (c : Setup) (i k : ℤ) (p : Phases g) (ω : Inputs) :=
  minimum c i k (fresh p.1) (fresh p.2) (ink i ω) (ink (i+1) ω)

theorem quotes_shift (hg : FrameAt g c) (i k : ℤ) (d e : Wall g) (ω η : Inputs) :
    quotes c i k d e ω η =
      quotes c 0 0 d e (Road.shift (place g c i k) ω) (Road.shift (place g c i k) η) := by
  have aux (a b x y : ℤ) (ω η : Inputs) :
      quotes c a b d e (Road.shift (place g c x y) ω) (Road.shift (place g c x y) η) ⊆
        quotes c (a+x) (b+y) d e ω η := by
    rintro q ⟨u,v,p,h⟩
    exact ⟨_,_,_,h.shift hg⟩
  refine Set.Subset.antisymm ?_ (by simpa only [zero_add] using aux 0 0 i k ω η)
  simpa only [add_neg_cancel,Road.shift_shift,← place_add,neg_add_cancel,place_zero,
    Road.shift_zero] using aux i k (-i) (-k) (Road.shift (place g c i k) ω)
      (Road.shift (place g c i k) η)

theorem costAt_eq (hg : FrameAt g c) (i k : ℤ) (p : Phases g) (ω : Inputs) :
    costAt c i k p ω = X c p (split i (i+1) (Road.shift (place g c i k) ω)) := by
  rw [costAt,minimum,quotes_shift hg]
  rfl

theorem costAt_measurable (hg : FrameAt g c) (hp : Passable g c) (i k : ℤ) (p : Phases g) :
    Measurable (costAt c i k p) :=
  minimum_measurable hg hp (ink_law c.Λ i).measurable (ink_law c.Λ (i+1)).measurable _ _ _ _

theorem fixed_law (hg : FrameAt g c) (hp : Passable g c) (i k : ℤ) (p : Phases g) :
    IdentDistrib (costAt c i k p) (X c p) (inputs c.Λ) (privateLaw c.Λ) := by
  have hs := (split_law c.Λ (show i ≠ i+1 by omega)).comp (shift_law c.Λ (place g c i k))
  refine ⟨(costAt_measurable hg hp i k p).aemeasurable,(X_measurable hg hp p).aemeasurable,?_⟩
  rw [← hs.map_eq,Measure.map_map (X_measurable hg hp p) hs.measurable]
  exact congrArg (Measure.map · (inputs c.Λ)) (funext (costAt_eq hg i k p))

theorem fixed_negative (hg : FrameAt g c) (hp : Passable g c) (p : Phases g) :
    Integrable (fun ξ => max 0 (-X c p ξ)) (privateLaw c.Λ) ∧
    ∫ ξ, max 0 (-X c p ξ) ∂privateLaw c.Λ ≤ 208000000 := by
  have hd := debt_small hg (draw p.1 0) (draw p.2 (0+1))
  have he := (fixed_law hg hp 0 0 p).comp
    (show Measurable (fun x : ℝ => max 0 (-x)) by fun_prop)
  have hm : ∀ᵐ ω ∂inputs c.Λ,
      max 0 (-costAt c 0 0 p ω) ≤ debt c (draw p.1 0) (draw p.2 (0+1)) ω := by
    filter_upwards [quote_bound hg (draw p.1 0) (draw p.2 (0+1))] with ω hω
    have hl := hω _ (minimum_mem hg hp _ _ _ _ _ _)
    exact max_le (debt_nonneg _ _ _ _) ((neg_le_neg hl).trans_eq (neg_neg _))
  have hi := hd.int.mono' he.aestronglyMeasurable_fst (hm.mono fun ω hω => by
    simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (le_max_left (0:ℝ) _)] using hω)
  refine ⟨he.integrable_iff.mp hi,?_⟩
  exact he.integral_eq.symm.le.trans ((integral_mono_ae hi hd.int hm).trans
    ((integral_mono hd.int hd.int.abs (fun _ => le_abs_self _)).trans hd.bound))

theorem costAt_clipped (hg : FrameAt g c) (hp : Passable g c)
    (i k : ℤ) (p : Phases g) (ω : Inputs) {A : ℝ} (ha : |costAt c i k p ω| ≤ A) :
    toll c i k (draw p.1 i) (draw p.2 (i+1)) A A ω = costAt c i k p ω := by
  have ha' := (abs_nonneg _).trans ha
  rw [toll,clip_eq hg ⟨_,minimum_mem hg hp _ _ _ _ _ _⟩ ha' ha']
  exact (congrArg (max (-A)) (min_eq_left (abs_le.mp ha).2)).trans
    (max_eq_right (abs_le.mp ha).1)

theorem costAt_uses (hg : FrameAt g c) (hp : Passable g c) (i k : ℤ) (p : Phases g) :
    Uses (neighborhood g c i k) (costAt c i k p) := by
  intro ω η he
  let A := max |costAt c i k p ω| |costAt c i k p η|
  have h := toll_uses hg i k (draw p.1 i) (draw p.2 (i+1)) A A ω η he
  rwa [costAt_clipped hg hp i k p ω (le_max_left _ _),
    costAt_clipped hg hp i k p η (le_max_right _ _)] at h

end
end KPZ.SelectedPaths.Arms
