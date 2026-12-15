module

public import KPZ.Response.ChoicePanels
public import Mathlib.Probability.Independence.Integration

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Harris
open scoped ENNReal

namespace Exposure

open ProbabilityTheory

variable {n : ℕ} {z m : ℝ}

def highest (J : Box) (r : History) : ℕ := J.sup (best r)

def tilted (J : Box) (z m : ℝ) (r : History) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (z * ((highest J r:ℝ) - m)))

def weight (S : Finset (Fin n)) (J : Fin n → Box) (z m E : ℝ)
    (r : Sequence n) : ℝ≥0∞ :=
  ENNReal.ofReal (exp E) * ∏ i ∈ S, tilted (J i) z m (r i)

theorem highest_mono {r s : History} (J : Box) (h : r.Sublist s) :
    highest J r ≤ highest J s :=
  Finset.sup_le fun i hi => (best_mono h i).trans (Finset.le_sup hi)

theorem tilted_mono (J : Box) (hz : 0 ≤ z) : Increasing (tilted J z m) := by
  intro r s hrs
  unfold tilted
  exact ENNReal.ofReal_le_ofReal (exp_monotone (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Nat.cast_le.mpr (highest_mono J hrs)) _) hz))

theorem weight_growing (S : Finset (Fin n)) (J : Fin n → Box) (hz : 0 ≤ z) (m E : ℝ) :
    Growing (weight S J z m E) := by
  intro r s hrs
  exact mul_le_mul_right (Finset.prod_le_prod fun i _ => tilted_mono (J i) hz (hrs i)) _

theorem mean_weight (B : Box) (t : Fin n → ℝ≥0) (J : Fin n → Box) (S : Finset (Fin n))
    (z m E : ℝ) :
    (∫⁻ r, weight S J z m E r ∂panelLaw B t) =
      ENNReal.ofReal (exp E) * ∏ i ∈ S, ∫⁻ p, tilted (J i) z m p ∂historyLaw B (t i) := by
  let X (i : Fin n) := tilted (J i) z m
  have hi : iIndepFun (fun i (r : Sequence n) => X i (r i)) (panelLaw B t) :=
    iIndepFun_pi (X := X) fun _ => (measurable_of_countable _).aemeasurable
  rw [show weight S J z m E = fun r => ENNReal.ofReal (exp E) * ∏ i ∈ S, X i (r i) from rfl,
    lintegral_const_mul _ (measurable_of_countable _),
    lintegral_prod_eq_prod_lintegral_of_indepFun S _ hi (fun _ => measurable_of_countable _)]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact (measurePreserving_eval (fun i => historyLaw B (t i)) i).lintegral_comp
    (measurable_of_countable (X i))

theorem fresh_weight (B : Box) (t : Fin n → ℝ≥0) (J : Fin n → Box) (S : Finset (Fin n))
    (E c : ℝ) (h : ∀ i ∈ S, (∫⁻ p, tilted (J i) z m p ∂historyLaw B (t i)) ≤
      ENNReal.ofReal (exp (-c))) :
    (∫⁻ r, weight S J z m E r ∂panelLaw B t) ≤ ENNReal.ofReal (exp (E - S.card*c)) := by
  rw [mean_weight,sub_eq_add_neg,← mul_neg,exp_add,exp_nat_mul,ENNReal.ofReal_mul
    (exp_pos E).le,ENNReal.ofReal_pow (exp_pos _).le,← Finset.prod_const]
  exact mul_le_mul_right (Finset.prod_le_prod h) _

def Avoids (x : ℤ) (w : Itinerary n) (S : Finset (Fin n)) (J : Fin n → Box)
    (z m E : ℝ) (r : Sequence n) : Prop :=
  ∃ (y : Fin n → ℤ) (u : Itinerary n),
    (∀ i ∈ S, y i ∈ J i ∧ Path (r i) (y i) (u i) ∧ ¬Meets (site x w i) (w i) (y i) (u i) (r i)) ∧
    -E ≤ ∑ i ∈ S, z * ((score (u i) : ℝ) - m)

theorem weight_le {x : ℤ} {w : Itinerary n} {r : Sequence n}
    {S : Finset (Fin n)} {J : Fin n → Box} {E : ℝ} (hz : 0 ≤ z)
    (hf : Follows x w r) (h : Avoids x w S J z m E r) :
    1 ≤ weight S J z m E (missed (site x w) w r) := by
  obtain ⟨y,u,hu,he⟩ := h
  let R := missed (site x w) w r
  let f (i : Fin n) := z * ((highest (J i) (R i):ℝ) - m)
  have h₁ : -E ≤ ∑ i ∈ S, f i := by
    refine he.trans (Finset.sum_le_sum ?_)
    intro i hi
    obtain ⟨hy,hp,hm⟩ := hu i hi
    have hv : Path (R i) (y i) (u i) := avoiding (hf i) hp hm
    have hg : score (u i) ≤ highest (J i) (R i) := hv.le_best.trans (Finset.le_sup hy)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Nat.cast_le.mpr hg) _) hz
  have h₂ := ENNReal.ofReal_le_ofReal (one_le_exp (x := E + ∑ i ∈ S, f i) (by linarith only [h₁]))
  rw [ENNReal.ofReal_one,exp_add,ENNReal.ofReal_mul (exp_pos _).le,exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)] at h₂
  exact h₂

/-- A competitor avoiding the selected path must achieve its required total
score across independent fresh panels.  The start boxes can depend on all
the chosen moves.  The competitor segments need not be connected. -/
theorem avoiding_bound (B : Box) (t : Fin n → ℝ≥0) (pay : ℤ → ℝ) (x : ℤ)
    (S : Finset (Fin n)) (J : Itinerary n → Fin n → Box) (hz : 0 ≤ z) (E c : ℝ)
    (h : ∀ w, ∀ i ∈ S, (∫⁻ p, tilted (J w i) z m p ∂historyLaw B (t i)) ≤
      ENNReal.ofReal (exp (-c))) :
    panelLaw B t {r | ∃ w, r ∈ choice pay x w ∧ Avoids x w S (J w) z m E r} ≤
      ENNReal.ofReal (exp (E - S.card*c)) := by
  apply le_trans _ (chosen B t pay x (fun w => weight S (J w) z m E)
    (fun _ => weight_growing _ _ hz _ _) (fun w => fresh_weight B t (J w) S E c (h w)))
  apply measure_mono
  rintro r ⟨w,hw,ha⟩
  exact ⟨w,hw,weight_le hz hw.1 ha⟩

end Exposure

end Response

end
end KPZ
