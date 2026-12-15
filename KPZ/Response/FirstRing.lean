module

public import KPZ.Response.MarkIntegral
public import KPZ.Response.PoissonHarris

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Harris
open scoped ENNReal

namespace Exposure

def firstWeight (x : ℤ) (F : History → ℝ≥0∞) (p : Pair) :=
  if x ∈ p.1 then 0 else F (p.1 ++ x :: p.2)

variable {x : ℤ} {B : Box} {F : History → ℝ≥0∞}

theorem total_first (h : ∀ r, x ∉ r → F r = 0) (r : History) :
    total x (firstWeight x F) r = F r := by
  induction r generalizing F with
  | nil => simp [total,cuts,h]
  | cons i r ih =>
    rw [total_cons]
    by_cases hi : i = x
    · subst i
      simp [total,prepend,firstWeight]
    have he : firstWeight x F ∘ prepend i = firstWeight x (F ∘ List.cons i) := by
      ext p
      simp [prepend,firstWeight,Ne.symm hi]
    rw [he,ite_eq_right hi,add_zero]
    exact ih (F := F ∘ List.cons i) (fun s hs => h (i::s) (by simp [Ne.symm hi,hs]))

theorem first_ring (hx : x ∈ B) (t : ℝ≥0) (h : ∀ r, x ∉ r → F r = 0) :
    ∫⁻ r, F r ∂historyLaw B t =
      ∫⁻ s in Set.Ioc (0:ℝ) t, ∫⁻ r, ∫⁻ q, firstWeight x F (r,q)
        ∂historyLaw B ((t:ℝ)-s).toNNReal ∂historyLaw B s.toNNReal := by
  refine (lintegral_congr (μ := historyLaw B t) (total_first h)).symm.trans ?_
  rw [← lintegral_box hx,box_integral hx]
  apply lintegral_congr
  intro s
  have hl : MeasurePreserving (atBox B) (cutsLaw t s)
      ((historyLaw B s.toNNReal).prod (historyLaw B ((t:ℝ)-s).toNNReal)) :=
    (clocks_in _ B).prod (clocks_in _ B)
  rw [hl.lintegral_comp .of_discrete,lintegral_prod _ Measurable.of_discrete.aemeasurable]

theorem no_ring (hx : x ∉ B) (t : ℝ≥0) (h : ∀ r, x ∉ r → F r = 0) :
    ∫⁻ r, F r ∂historyLaw B t = 0 := by
  rw [history_integral]
  have he (n : ℕ) : (∑ r ∈ words B n, F r) = 0 :=
    Finset.sum_eq_zero (fun _ hr => h _ (fun h' => hx ((mem_words.mp hr).2 _ h')))
  simp [he]

end Exposure

end Response

end
end KPZ
