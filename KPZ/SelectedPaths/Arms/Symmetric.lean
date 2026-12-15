module

public import KPZ.SelectedPaths.Arms.Clip

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Hull Lower Sharp

noncomputable section

open Panels

variable {g : Grid} {c : Setup} {A B K ζ : ℝ}

theorem raise_floor (c : Setup) (a b : End g) (A B : ℝ) (ω : Inputs) :
    toll c 0 0 a b A A ω ≤ max (-A) (toll c 0 0 a b A B ω) := by
  by_contra! h
  have h₁ := (le_max_left _ _).trans_lt h
  have h₂ := (le_max_right _ _).trans_lt h
  unfold toll at h₂
  rcases clip_lt.mp h₂ with h'|⟨u,v,p,ha,hb,hp,_,ht⟩
  · exact h'.not_ge (toll_le _ _ _ _ _ _ _ _)
  exact (lt_irrefl _ (clip_lt.mpr (.inr ⟨u,v,p,ha,hb,hp,h₁,ht⟩)))

def loss (g : Grid) (c : Setup) (A : ℝ) :=
  (∑ p : Phases g, (inputs c.Λ).real {ω | A < debt c (draw p.1 0) (draw p.2 (0+1)) ω}) /
    Fintype.card (Phases g)

theorem loss_nonneg (g : Grid) (c : Setup) (A : ℝ) : 0 ≤ loss g c A :=
  div_nonneg (Finset.sum_nonneg fun _ _ => measureReal_nonneg) (phases_pos g).le

theorem compare_mean (hf : FrameAt g c) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    mixedMean g c A A ≤ mixedMean g c A B + B*loss g c A := by
  have h (a b : End g) :
      ∫ ω, toll c 0 0 a b A A ω ∂inputs c.Λ ≤
        (∫ ω, toll c 0 0 a b A B ω ∂inputs c.Λ) + B*(inputs c.Λ).real {ω | A < debt c a b ω} := by
    have he : MeasurableSet {ω | A < debt c a b ω} :=
      measurableSet_lt measurable_const (debt_small hf a b).meas
    rw [← integral_bit he,← integral_const_mul,← integral_add
      (toll_integrable ha hb _ _ _ _ _) ((bit_regular he _).int.const_mul _)]
    apply integral_mono_ae (toll_integrable ha ha _ _ _ _ _)
      ((toll_integrable ha hb _ _ _ _ _).add ((bit_regular he _).int.const_mul _))
    filter_upwards [toll_lower hf a b ha B] with ω hω
    apply (raise_floor _ _ _ _ _ _).trans
    rw [Pi.add_apply]
    by_cases hx : A < debt c a b ω
    · rw [Panels.bit,ite_eq_left hx,mul_one]
      apply max_le _ (le_add_of_nonneg_right hb)
      linarith only [toll_ge ha hb c 0 0 a b ω,ha]
    rw [Panels.bit,ite_eq_right hx,mul_zero,add_zero]
    exact max_le ((neg_le_neg (le_of_not_gt hx)).trans hω) le_rfl
  rw [mixedMean_eq hf,mixedMean_eq hf,loss,← mul_div_assoc,← add_div,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _ _) (phases_pos g).le

theorem sum_loss (hf : FrameAt g c) (ha : 0 < A) (d : ℕ) :
    ∑ j ∈ Finset.range d, scale A j * loss g c (scale A j) ≤ 2*208000000 := by
  simp only [loss,← mul_div_assoc,Finset.mul_sum]
  rw [← Finset.sum_div,div_le_iff₀ (phases_pos g),Finset.sum_comm]
  apply (Finset.sum_le_card_nsmul _ _ _ fun p _ =>
    moment_levels ha (debt_small hf (draw p.1 0) (draw p.2 (0+1))) d).trans_eq
  rw [Finset.card_univ,nsmul_eq_mul,mul_comm]

def Budget (A K : ℝ) (d : ℕ) (f : ℝ → ℝ) :=
  (∀ u, 0 ≤ f u) ∧ ∑ j ∈ Finset.range d, scale A j*f (scale A j) ≤ 2*K

theorem symmetric_choice (hf : FrameAt g c) (hζ : 0 < ζ) (hA : 0 < A) (hB : 0 ≤ B)
    {d : ℕ} {f : ℝ → ℝ} (hy : Budget A K d f)
    (hd : B*(2*208000000)+2*K < d*(ζ/2))
    (h : ∀ j < d, mixedMean g c (scale A j) (B*scale A j) ≤ ζ/2) :
    ∃ j < d, mixedMean g c (scale A j) (scale A j) ≤ ζ ∧
      scale A j * f (scale A j) ≤ ζ := by
  let r (j : ℕ) := scale A j*loss g c (scale A j)
  let s (j : ℕ) := scale A j*f (scale A j)
  have hr : ∑ j ∈ Finset.range d, r j ≤ 2*208000000 :=
    sum_loss hf hA d
  have hs : ∑ j ∈ Finset.range d, s j ≤ 2*K := hy.2
  have hex : ∃ j < d, B*r j + s j ≤ ζ/2 := by
    by_contra! h'
    have hl := Finset.sum_le_sum (s := Finset.range d)
      (fun j hj => (h' j (Finset.mem_range.mp hj)).le)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hl
    exact hd.not_ge (hl.trans (add_le_add (mul_le_mul_of_nonneg_left hr hB) hs))
  obtain ⟨j,hj,hj'⟩ := hex
  have ha := (hA.trans_le (scale_ge hA j)).le
  have hr' : 0 ≤ B*r j := mul_nonneg hB (mul_nonneg ha (loss_nonneg _ _ _))
  have hs' : 0 ≤ s j := mul_nonneg ha (hy.1 _)
  refine ⟨j,hj,(compare_mean hf ha (mul_nonneg hB ha)).trans ?_,?_⟩
  · rw [mul_assoc B]
    change _ + B*r j ≤ ζ
    linarith only [hj',hs',h j hj]
  change s j ≤ ζ
  linarith only [hζ,hr',hj']

end
end KPZ.SelectedPaths.Arms
