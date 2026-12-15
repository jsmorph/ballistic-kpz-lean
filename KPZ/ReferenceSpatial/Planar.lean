module

public import KPZ.ReferenceSpatial.Split

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
variable {f g : Track}

theorem Route.lower (hf : Route f i j m) (hg : Route g k l m) (hi : i ≤ k) (hj : j ≤ l) :
    Route (f ⊓ g) i j m := by
  refine ⟨?_,?_,?_⟩
  · exact (congrArg₂ min hf.initial hg.initial).trans (min_eq_left hi)
  · exact (congrArg₂ min hf.terminal hg.terminal).trans (min_eq_left hj)
  intro r hr
  have ha := hf.step _ hr
  have hb := hg.step _ hr
  simp only [Pi.inf_apply]
  omega

theorem Route.upper (hf : Route f i j m) (hg : Route g k l m) (hi : i ≤ k) (hj : j ≤ l) :
    Route (f ⊔ g) k l m := by
  refine ⟨?_,?_,?_⟩
  · exact (congrArg₂ max hf.initial hg.initial).trans (max_eq_right hi)
  · exact (congrArg₂ max hf.terminal hg.terminal).trans (max_eq_right hj)
  intro r hr
  have ha := hf.step _ hr
  have hb := hg.step _ hr
  simp only [Pi.sup_apply]
  omega

theorem price_order (z : Environment) (f g : Track) (m : ℕ) :
    price z (f ⊓ g) m + price z (f ⊔ g) m = price z f m + price z g m := by
  unfold price
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.inf_apply,Pi.sup_apply]
  rcases le_total (f (k+1)) (g (k+1)) with h|h
  · rw [min_eq_left h,max_eq_right h]
  rw [min_eq_right h,max_eq_left h,add_comm]

theorem Optimal.order (hf : Optimal z f i j m) (hg : Optimal z g k l m)
    (hi : i ≤ k) (hj : j ≤ l) :
    Optimal z (f ⊓ g) i j m ∧ Optimal z (f ⊔ g) k l m := by
  have ha := hf.toRoute.lower hg.toRoute hi hj
  have hb := hf.toRoute.upper hg.toRoute hi hj
  have he := price_order z f g m
  rw [hf.score,hg.score] at he
  exact ⟨⟨ha,(ha.bound z).antisymm (by linarith only [he,hb.bound z])⟩,
    ⟨hb,(hb.bound z).antisymm (by linarith only [he,ha.bound z])⟩⟩

def Confined (i : ℤ) (m : ℕ) (B : ℝ) (z : Environment) : Prop :=
  ∃ f, Optimal z f i (m+i) (2*m) ∧
    ∀ r ≤ 2*m, |2*((f r:ℝ)-i)-(r:ℕ)| ≤ B

def band (a b : ℤ) (B : ℝ) : Set (ℤ × ℤ) :=
  {p | 2*(a:ℝ)-B ≤ 2*(p.2:ℝ)-((p.1:ℝ)+1) ∧
    2*(p.2:ℝ)-((p.1:ℝ)+1) ≤ 2*(b:ℝ)+B}

theorem stay (ha : Confined k m B z) (hb : Confined l m B z)
    (hi : k ≤ i) (hi' : i ≤ l) (hj : k ≤ j) (hj' : j ≤ l)
    (hr : l ≤ k+m) :
    ∃ f, Optimal z f i (m+j) (2*m) ∧ ∀ r : ℕ, r < 2*m → ((r:ℤ),f (r+1)) ∈ band k l B := by
  obtain ⟨f,hf,ha⟩ := ha
  obtain ⟨g,hg,hb⟩ := hb
  obtain ⟨v,hv⟩ := optimal z (show i ≤ (m:ℤ)+j by omega)
    (show (m:ℤ)+j ≤ i+↑(2*m:ℕ) by omega)
  have h₀ := (hf.order hv hi (by omega)).2
  have h₁ := (h₀.order hg hi' (by omega)).1
  refine ⟨_,h₁,?_⟩
  intro r hr'
  have hl := (abs_le.mp (ha (r+1) hr')).1
  have hu := (abs_le.mp (hb (r+1) hr')).2
  have hm : (k:ℝ) ≤ l := by exact_mod_cast hi.trans hi'
  rw [band,mem_ofPred_eq]
  simp only [Pi.inf_apply,Pi.sup_apply]
  push_cast at hl hu ⊢
  constructor
  · rw [le_sub_iff_add_le]
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    refine le_min ?_ ?_
    · have hs := (show (f (r+1):ℝ) ≤ max (f (r+1):ℝ) (v (r+1):ℝ) from le_max_left _ _)
      linarith only [hs,hl]
    have hn := (abs_le.mp (hb (r+1) hr')).1
    push_cast at hn
    linarith only [hm,hn]
  have hs := min_le_right (max (f (r+1):ℝ) (v (r+1):ℝ)) (g (r+1):ℝ)
  linarith only [hs,hu]

theorem point_le (ha : Confined k m B z) (hb : Confined l m B z)
    (hi : k ≤ i) (hi' : i ≤ l) (hj : k ≤ j) (hj' : j ≤ l)
    (hr : l ≤ k+m)
    (he : ∀ p ∈ band k l B, z p.1 p.2 = z' p.1 p.2) :
    point z i (2*m) (m+j) ≤ point z' i (2*m) (m+j) := by
  obtain ⟨f,hf,hh⟩ := stay ha hb hi hi' hj hj' hr
  rw [← hf.score]
  refine le_trans (le_of_eq ?_) (hf.toRoute.bound z')
  refine Finset.sum_congr rfl fun r hr => ?_
  exact congrArg (·-2) (he _ (hh r (Finset.mem_range.mp hr)))

theorem point_eq (ha : Confined k m B z) (hb : Confined l m B z)
    (ha' : Confined k m B z') (hb' : Confined l m B z')
    (hi : k ≤ i) (hi' : i ≤ l) (hj : k ≤ j) (hj' : j ≤ l)
    (hr : l ≤ k+m)
    (he : ∀ p ∈ band k l B, z p.1 p.2 = z' p.1 p.2) :
    point z i (2*m) (m+j) = point z' i (2*m) (m+j) :=
  le_antisymm (point_le ha hb hi hi' hj hj' hr he)
    (point_le ha' hb' hi hi' hj hj' hr (fun p hp => (he p hp).symm))

end
end KPZ.ReferenceSpatial
