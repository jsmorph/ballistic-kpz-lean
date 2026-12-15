module

public import KPZ.Sharp.Menu

@[expose] public section

namespace KPZ.SelectedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω : Inputs} {u M a ε δ H p K : ℝ}
  {U : Ultrafilter ℕ} {C : ℕ → Setup}

open Sharp
variable {g : Grid} {A B ζ : ℝ}

theorem raise_floor (g : Grid) (c : Setup) (k : ℤ) (A B : ℝ) (ω : Inputs) :
    edge g c 0 k A A ω ≤ max (-A) (edge g c 0 k A B ω) := by
  by_contra! h
  obtain ⟨a,b,q,w,hl,hq⟩ := edge_realize ((le_max_right _ _).trans_lt h) (edge_le _ _ _ _ _ _ _)
  exact (max_lt ((le_max_left _ _).trans_lt h) hq).not_ge (hl.le A A)

theorem compare_mean (hf : FrameAt g c) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Sharp.mean g c A A ≤ Sharp.mean g c A B + B*(inputs c.Λ).real {ω | A < debt c ω} := by
  let E := fun ω => A < debt c ω
  have he : MeasurableSet {ω | E ω} := measurableSet_lt measurable_const (debt_small c).meas
  have h (k : Fin g.rows) :
      ∫ ω, edge g c 0 k A A ω ∂inputs c.Λ ≤
        (∫ ω, edge g c 0 k A B ω ∂inputs c.Λ) + B*(inputs c.Λ).real {ω | E ω} := by
    rw [← integral_bit he,← integral_const_mul,← integral_add
      (edge_integrable ha hb _ _ _ _) ((bit_regular he _).int.const_mul _)]
    apply integral_mono_ae (edge_integrable ha ha _ _ _ _)
      ((edge_integrable ha hb _ _ _ _).add ((bit_regular he _).int.const_mul _))
    filter_upwards [debt_lower hf ha B] with ω hω
    apply (raise_floor _ _ _ _ _ _).trans
    rw [Pi.add_apply]
    by_cases hx : E ω
    · rw [Panels.bit,ite_eq_left hx,mul_one]
      apply max_le _ (le_add_of_nonneg_right hb)
      linarith only [edge_lower ha hb g c 0 k ω,ha]
    rw [Panels.bit,ite_eq_right hx,mul_zero,add_zero]
    exact max_le ((neg_le_neg (le_of_not_gt hx)).trans (hω k)) le_rfl
  unfold Sharp.mean
  have hp := (Nat.cast_pos (α := ℝ)).mpr g.rows_pos
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',mul_comm _ (g.rows:ℝ)]
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun k _ => h k

variable {ι : Type*} [Fintype ι] {Y : ι → Inputs → ℝ}

theorem symmetric_choice (hf : FrameAt g c) (hζ : 0 < ζ) (hA : 0 < A) (hB : 0 ≤ B)
    (hy : ∀ i, Small c.Λ (Y i) K) {d : ℕ}
    (hd : B*(2*2000000000)+Fintype.card ι*(2*K) < d*(ζ/2))
    (h : ∀ j < d, Sharp.mean g c (scale A j) (B*scale A j) ≤ ζ/2) :
    ∃ j < d, Sharp.mean g c (scale A j) (scale A j) ≤ ζ ∧
      scale A j * ∑ i, (inputs c.Λ).real {ω | scale A j < Y i ω} ≤ ζ := by
  let r (j : ℕ) := scale A j*(inputs c.Λ).real {ω | scale A j < debt c ω}
  let s (j : ℕ) := scale A j*∑ i, (inputs c.Λ).real {ω | scale A j < Y i ω}
  have hr : ∑ j ∈ Finset.range d, r j ≤ 2*2000000000 :=
    moment_levels hA (debt_small c) d
  have hs : ∑ j ∈ Finset.range d, s j ≤ Fintype.card ι*(2*K) := by
    simp only [s,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply (Finset.sum_le_card_nsmul _ _ _ fun i _ => moment_levels hA (hy i) d).trans_eq
    rw [Finset.card_univ,nsmul_eq_mul]
  have hex : ∃ j < d, B*r j + s j ≤ ζ/2 := by
    by_contra! h'
    have hl := Finset.sum_le_sum (s := Finset.range d)
      (fun j hj => (h' j (Finset.mem_range.mp hj)).le)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hl
    exact hd.not_ge (hl.trans (add_le_add (mul_le_mul_of_nonneg_left hr hB) hs))
  obtain ⟨j,hj,hj'⟩ := hex
  have ha := (hA.trans_le (scale_ge hA j)).le
  have hr' : 0 ≤ B*r j := mul_nonneg hB (mul_nonneg ha measureReal_nonneg)
  have hs' : 0 ≤ s j := mul_nonneg ha (Finset.sum_nonneg fun _ _ => measureReal_nonneg)
  refine ⟨j,hj,(compare_mean hf ha (mul_nonneg hB ha)).trans ?_,?_⟩
  · rw [mul_assoc B]
    change _ + B*r j ≤ ζ
    linarith only [hj',hs',h j hj]
  change s j ≤ ζ
  linarith only [hζ,hr',hj']

end
end KPZ.SelectedPaths
