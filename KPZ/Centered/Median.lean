module

public import KPZ.Centered.Budget

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

theorem median_interval {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f : Ω → ℝ} (hf : Measurable f) (hi : Integrable f ν)
    {M : ℝ} (hM : 0 < M) :
    ∃ m : ℝ, 1/2 ≤ ν.real {x | f x ≤ m+M} ∧ 1/2 ≤ ν.real {x | m-M ≤ f x} := by
  let R := 2 * (∫ x, |f x| ∂ν) + 1
  have hP : 0 < R := by
    unfold R
    have h := integral_nonneg (μ := ν) (fun x => abs_nonneg (f x))
    positivity
  have hr : ν.real {x | R ≤ |f x|} < 1/2 := by
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all ν fun x => abs_nonneg (f x)) hi.abs R
    apply lt_of_mul_lt_mul_left _ hP.le
    apply h.trans_lt
    unfold R
    linarith
  let S := {a : ℝ | 1/2 ≤ ν.real {x | f x ≤ a}}
  have hs : S.Nonempty := by
    refine ⟨R,?_⟩
    have h := measureReal_mono (μ := ν) (show {x | f x ≤ R}ᶜ ⊆ {x | R ≤ |f x|} from
      fun x hx => (not_le.mp (show ¬ f x ≤ R from hx)).le.trans (le_abs_self _))
    rw [measureReal_compl (measurableSet_le hf measurable_const),probReal_univ] at h
    change 1/2 ≤ _
    linarith
  have hb : BddBelow S := by
    refine ⟨-R,?_⟩
    intro a ha
    by_contra! he
    exact hr.not_ge ((show 1/2 ≤ ν.real {x | f x ≤ a} from ha).trans
      (measureReal_mono (fun x hx => neg_le_abs (f x) |>.trans' (by
        change f x ≤ a at hx
        linarith))))
  refine ⟨sInf S,?_,?_⟩
  · obtain ⟨a,ha,h⟩ := exists_lt_of_csInf_lt hs (lt_add_of_pos_right _ hM)
    exact (show 1/2 ≤ ν.real {x | f x ≤ a} from ha).trans
      (measureReal_mono (fun _ hx => le_trans hx h.le))
  have h : ν.real {x | f x ≤ sInf S-M} < 1/2 := lt_of_not_ge fun hz =>
    (sub_lt_self _ hM).not_ge (csInf_le hb (show sInf S-M ∈ S from hz))
  have hy := measureReal_mono (μ := ν)
    (show {x | sInf S-M ≤ f x}ᶜ ⊆ {x | f x ≤ sInf S-M} from fun x hx => (not_le.mp (show ¬ sInf S-M ≤ f x from hx)).le)
  rw [measureReal_compl (measurableSet_le measurable_const hf),probReal_univ] at hy
  linarith

private theorem iterate_tail {p : ℕ → ℝ} {e : ℝ} (he : 0 ≤ e) (h₀ : p 0 ≤ 1)
    (hp : ∀ n, p (n+1)/2 ≤ p n/8 + 4*e) (k : ℕ) : p k ≤ exp (-(k:ℝ)/2) + 16*e := by
  induction k with
  | zero => simp; linarith
  | succ k ih =>
    rw [Nat.cast_succ,show -((k:ℝ)+1)/2 = -(k:ℝ)/2 + -1/2 by ring,exp_add]
    have hg := mul_le_mul_of_nonneg_left (add_one_le_exp (-1/2)) (exp_pos (-(k:ℝ)/2)).le
    linarith [hp k,exp_pos (-(k:ℝ)/2)]

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] {F : (ι → X) → ℝ} {G : Set (ι → X)}
  {M : ℝ} (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]

theorem median_tail {m e : ℝ} (hM : 0 < M) (he : 0 ≤ e)
    (hm : 1/2 ≤ (Measure.pi μ).real {x | F x ≤ m+M})
    (hₘ : 1/2 ≤ (Measure.pi μ).real {x | m-M ≤ F x})
    (hsep : ∀ a, (Measure.pi μ).real {x | F x ≤ a} * (Measure.pi μ).real {x | a+4*M ≤ F x} ≤
      (Measure.pi μ).real (window F a M) / 8 + 4*e) (k : ℕ) :
    (Measure.pi μ).real {x | (5*k+1)*M < |F x-m|} ≤ 2*exp (-(k:ℝ)/2) + 32*e := by
  let ν := Measure.pi μ
  let r (n : ℕ) := (5*(n:ℝ)+1)*M
  have hp (n : ℕ) : M ≤ r n := by unfold r; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hs (n : ℕ) : r (n+1) = r n + 5*M := by unfold r; push_cast; ring
  have h₁ : ν.real {x | m+r k ≤ F x} ≤ exp (-(k:ℝ)/2) + 16*e := by
    refine iterate_tail (p := fun n => ν.real {x | m+r n ≤ F x}) he measureReal_le_one ?_ k
    intro n
    have h := hsep (m+r n+M)
    rw [show m+r n+M+4*M = m+r (n+1) by rw [hs]; ring] at h
    have hl : 1/2 ≤ ν.real {x | F x ≤ m+r n+M} :=
      hm.trans (measureReal_mono (fun x hx => by
        change F x ≤ m+M at hx
        change F x ≤ _
        linarith [hp n]))
    have hw : ν.real (window F (m+r n+M) M) ≤ ν.real {x | m+r n ≤ F x} :=
      measureReal_mono (fun x hx => by
        have hu : m+r n+M-M < F x := hx.1
        change _ ≤ F x
        linarith)
    have hu := mul_le_mul_of_nonneg_right hl
      (measureReal_nonneg (μ := ν) (s := {x | m+r (n+1) ≤ F x}))
    unfold ν at *
    linarith only [h,hu,hw]
  have h₂ : ν.real {x | F x ≤ m-r k} ≤ exp (-(k:ℝ)/2) + 16*e := by
    refine iterate_tail (p := fun n => ν.real {x | F x ≤ m-r n}) he measureReal_le_one ?_ k
    intro n
    have h := hsep (m-r (n+1))
    have hl : 1/2 ≤ ν.real {x | m-r (n+1)+4*M ≤ F x} :=
      hₘ.trans (measureReal_mono (fun x hx => by
        change m-M ≤ F x at hx
        change _ ≤ F x
        linarith [hp n,hs n]))
    have hw : ν.real (window F (m-r (n+1)) M) ≤ ν.real {x | F x ≤ m-r n} :=
      measureReal_mono (fun x hx => by
        have hu : F x < m-r (n+1)+4*M := hx.2
        change F x ≤ _
        linarith [hs n])
    have hu := mul_le_mul_of_nonneg_left hl
      (measureReal_nonneg (μ := ν) (s := {x | F x ≤ m-r (n+1)}))
    unfold ν at *
    linarith only [h,hu,hw]
  apply le_trans _ ((show ν.real ({x | m+r k ≤ F x} ∪ {x | F x ≤ m-r k}) ≤ _
    from measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq ?_)))
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro x hx
    change r k < |F x-m| at hx
    rcases lt_abs.mp hx with h|h
    · left; change _ ≤ F x; linarith
    right; change F x ≤ _; linarith
  ring

theorem Budget.median (hg : Budget F G M) (hG : MeasurableSet G)
    (hM : 0 < M) (hf : Measurable F) (hi : Integrable F (Measure.pi μ)) :
    ∃ m : ℝ, ∀ k : ℕ, (Measure.pi μ).real {x | (5*k+1)*M < |F x-m|} ≤
      2 * exp (-(k:ℝ)/2) + 32 * Fintype.card ι * (Measure.pi μ).real Gᶜ := by
  classical
  let e := (Fintype.card ι:ℝ) * (Measure.pi μ).real Gᶜ
  have he : 0 ≤ e := by unfold e; positivity
  obtain ⟨m,hm,hₘ⟩ := median_interval hf hi hM
  refine ⟨m,fun k => ?_⟩
  have hs := median_tail μ hM he hm hₘ (fun a => by
    unfold e
    rw [← mul_assoc 4]
    exact hg.separate μ hG hM hf a) k
  unfold e at hs
  rwa [← mul_assoc 32] at hs

end
end KPZ.Centered
