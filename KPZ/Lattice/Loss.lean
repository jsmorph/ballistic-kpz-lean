module

public import KPZ.Lattice.Classes
public import KPZ.Lattice.Deletion

@[expose] public section

namespace KPZ.Lattice

open Penalty Resample MeasureTheory ProbabilityTheory
noncomputable section

variable {S : Finset Point} {B : ℝ} {z : Point} {L : ℕ}

def trim (S : Finset Point) (B : ℝ) (x : S → ℝ) (y : Point) :=
  if h : y ∈ S then max 0 (min B (x ⟨y,h⟩)) else 0

def reward (S : Finset Point) (z : Point) (L : ℕ) (B : ℝ) (x : S → ℝ) :=
  maximum S z L (trim S B x)

theorem trim_nonneg (x : S → ℝ) (y : Point) : 0 ≤ trim S B x y := by
  unfold trim
  split <;> simp

theorem trim_upper (hB : 0 ≤ B) (x : S → ℝ) (y : Point) : trim S B x y ≤ B := by
  unfold trim
  split
  · exact max_le hB (min_le_left _ _)
  exact hB

theorem reward_measurable (S z L B) : Measurable (reward S z L B) := by
  apply measurable_maximum (Z := fun y x => trim S B x y)
  intro y hy
  simp only [trim,dite_eq_left hy]
  exact measurable_const.max (measurable_const.min (measurable_pi_apply _))

theorem reward_bound (hB : 0 ≤ B) (x : S → ℝ) :
    |reward S z L B x| ≤ (L+1)*B := by
  unfold reward
  rw [abs_of_nonneg (maximum_nonneg _ _ _ _)]
  apply maximum_le
  intro T _ h
  apply (Finset.sum_le_sum (fun y _ => trim_upper hB x y)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.card) hB

theorem trim_other (i : S) (x : S → ℝ) {y : Point} (hy : y ≠ i.val) :
    trim S B (erase i x) y = trim S B x y := by
  unfold trim
  split
  next h =>
    have hn : (⟨y,h⟩ : S) ≠ i := fun he => hy (congrArg Subtype.val he)
    rw [erase,Function.update_of_ne hn]
  rfl

theorem reward_decrease (i : S) (x : S → ℝ) :
    reward S z L B (erase i x) ≤ reward S z L B x := by
  apply maximum_mono (Finset.Subset.refl _)
  intro y hy
  by_cases he : y = i.val
  · subst y
    simp [trim,i.prop,erase]
  exact le_of_eq (trim_other i x he)

theorem reward_drop (x : S → ℝ) {T : Finset Point}
    (ht : T ⊆ S) (h : Tour z L T) (he : maximum S z L (trim S B x) = ∑ y ∈ T, trim S B x y)
    (i : S) : reward S z L B x - reward S z L B (erase i x) ≤
      if i.val ∈ T then trim S B x i.val else 0 := by
  rw [reward,he]
  apply le_trans (sub_le_sub_left (h.le_maximum ht (trim S B (erase i x))) _)
  rw [← Finset.sum_sub_distrib]
  have hv (y : Point) (_ : y ∈ T) :
      trim S B x y - trim S B (erase i x) y ≤ if y = i.val then trim S B x y else 0 := by
    split
    · exact sub_le_self _ (trim_nonneg _ _)
    next hy => rw [trim_other i x hy,sub_self]
  apply (Finset.sum_le_sum hv).trans
  simp

theorem reward_loss (hB : 0 ≤ B) (x : S → ℝ) :
    ∑ i, loss (reward S z L B) i x ≤ (L+1)*B^2 := by
  obtain ⟨T,ht,h,he⟩ := maximum_achieved S z L (trim S B x)
  let d (y : Point) := if y ∈ T then B else 0
  have hd (i : S) : reward S z L B x - reward S z L B (erase i x) ≤ d i := by
    apply (reward_drop x ht h he i).trans
    unfold d
    split
    · exact trim_upper hB _ _
    exact le_rfl
  calc
    _ ≤ ∑ i : S, (d i.val)^2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (sub_nonneg.mpr (reward_decrease i x)) (hd i) 2
    _ = (T.card:ℝ)*B^2 := by
      rw [Finset.univ_eq_attach,Finset.sum_attach S (fun y => (d y)^2)]
      have hf : S.filter (fun y => y ∈ T) = T := by
        ext y
        exact Finset.mem_filter.trans (and_iff_right_of_imp (fun hy => ht hy))
      simp only [d,ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
        ← Finset.sum_filter,hf,Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h.card) (sq_nonneg _)

theorem reward_eq {f : Point → ℝ} (hf : ∀ y ∈ S, f y ∈ Set.Icc 0 B) (z L) :
    reward S z L B (fun i => f i) = maximum S z L f := by
  have he (y : Point) (hy : y ∈ S) : trim S B (fun i => f i) y = f y := by
    rw [trim,dite_eq_left hy,min_eq_right (hf y hy).2,max_eq_right (hf y hy).1]
  exact le_antisymm (maximum_mono (Finset.Subset.refl S) (fun y hy => (he y hy).le) z L)
    (maximum_mono (Finset.Subset.refl S) (fun y hy => (he y hy).ge) z L)

theorem IndependentOn.variance_maximum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Point → Ω → ℝ} (h : IndependentOn μ Z S)
    (hZ : ∀ y ∈ S, Measurable (Z y)) (hB : 0 ≤ B)
    (hb : ∀ y ∈ S, ∀ ω, Z y ω ∈ Set.Icc 0 B) (z L) :
    Var[fun ω => maximum S z L (fun y => Z y ω); μ] ≤ (L+1)*B^2 := by
  let ν (i : S) := μ.map (Z i)
  have hm (i : S) := (hZ i i.prop).aemeasurable (μ := μ)
  have (i : S) : IsProbabilityMeasure (ν i) :=
    (Measure.isProbabilityMeasure_map_iff (hm i)).mpr inferInstance
  have hg : Measurable (fun (ω : Ω) (i : S) => Z i ω) :=
    measurable_pi_iff.mpr (fun i => hZ i i.prop)
  have hv := variance_by_deletion ν (reward_measurable S z L B)
    (reward_bound hB) reward_decrease (reward_loss hB)
  have he : μ.map (fun (ω : Ω) (i : S) => Z i ω) = Measure.pi ν :=
    iIndepFun.map_fun_eq_pi_map hm h
  rw [← he,variance_map (reward_measurable _ _ _ _).aemeasurable hg.aemeasurable] at hv
  have hr : reward S z L B ∘ (fun (ω : Ω) (i : S) => Z i ω) =
      (fun ω => maximum S z L (fun y => Z y ω)) :=
    funext fun ω => reward_eq (f := fun y => Z y ω) (fun y hy => hb y hy ω) z L
  rwa [hr] at hv

end
end KPZ.Lattice
