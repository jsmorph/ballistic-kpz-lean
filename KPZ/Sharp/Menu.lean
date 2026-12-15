module

public import KPZ.Sharp.Negative

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower

variable {Λ D : ℕ} {M η K A ζ : ℝ} {g : Grid} {C : ℕ → Setup}
  {Y : Inputs → ℝ} {U : Ultrafilter ℕ}

theorem bit_regular {E : Inputs → Prop} (he : MeasurableSet {ω | E ω}) (Λ : ℕ) :
    Regular Λ (fun ω => Panels.bit (E ω)) :=
  ⟨bit_measurable he,by rw [bit_indicator]; exact (integrable_const _).indicator he⟩

theorem integral_bit {E : Inputs → Prop} (he : MeasurableSet {ω | E ω}) (Λ : ℕ) :
    ∫ ω, Panels.bit (E ω) ∂inputs Λ = (inputs Λ).real {ω | E ω} := by
  rw [bit_indicator E,integral_indicator_one he]

def scale (M : ℝ) (j : ℕ) := M*2^j

theorem scale_succ (M : ℝ) (j : ℕ) : scale M (j+1) = 2*scale M j := by
  rw [scale,scale,pow_succ]; ring

theorem scale_ge (hm : 0 < M) (j : ℕ) : M ≤ scale M j :=
  le_mul_of_one_le_right hm.le (one_le_pow₀ (by norm_num))

theorem sum_levels (hm : 0 < M) (y : ℝ) (d : ℕ) :
    ∑ j ∈ Finset.range d, scale M j*Panels.bit (scale M j < y) ≤ 2*|y| ∧
    ∑ j ∈ Finset.range d, scale M j*Panels.bit (scale M j < y) ≤ scale M d := by
  induction d with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact ⟨by positivity,hm.le.trans (scale_ge hm _)⟩
  | succ d ih =>
    rw [Finset.sum_range_succ,scale_succ]
    have h₁ := hm.trans_le (scale_ge hm d)
    by_cases h : scale M d < y
    · rw [Panels.bit,ite_eq_left h,mul_one]
      constructor <;> linarith only [ih,h,le_abs_self y]
    rw [Panels.bit,ite_eq_right h,mul_zero,add_zero]
    exact ⟨ih.1,by linarith only [ih.2,h₁]⟩

theorem moment_levels (hm : 0 < M) (hy : Small Λ Y K) (d : ℕ) :
    ∑ j ∈ Finset.range d, scale M j*(inputs Λ).real {ω | scale M j < Y ω} ≤ 2*K := by
  let F (j : ℕ) (ω : Inputs) := scale M j*Panels.bit (scale M j < Y ω)
  have he (j) : MeasurableSet {ω | scale M j < Y ω} := measurableSet_lt measurable_const hy.meas
  have hi (j) (_ : j ∈ Finset.range d) : Integrable (F j) (inputs Λ) :=
    (bit_regular (he j) _).int.const_mul _
  have hf := integral_mono (integrable_finsetSum _ hi) (hy.int.abs.const_mul 2)
    (fun ω => (sum_levels hm (Y ω) d).1)
  rw [integral_finsetSum _ hi,integral_const_mul] at hf
  have hh (j) : ∫ ω, F j ω ∂inputs Λ = scale M j*(inputs Λ).real {ω | scale M j < Y ω} := by
    unfold F
    rw [integral_const_mul,integral_bit (he j)]
  simp_rw [hh] at hf
  exact hf.trans (mul_le_mul_of_nonneg_left hy.bound (by norm_num))

theorem level_choice {ι : Type*} [Fintype ι] (Y : ι → Inputs → ℝ)
    (hm : 0 < M) (hy : ∀ i, Small Λ (Y i) K) {d : ℕ}
    (hd : Fintype.card ι*(2*K) < d*η) :
    ∃ j < d, ∀ i, scale M j*(inputs Λ).real {ω | scale M j < Y i ω} ≤ η := by
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => moment_levels hm (hy i) d)
  rw [Finset.sum_comm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  by_contra! h
  apply hd.not_ge
  apply le_trans _ he
  rw [← nsmul_eq_mul,← Finset.card_range d,← Finset.sum_const,Finset.card_range]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨i,hi⟩ := h j (Finset.mem_range.mp hj)
  exact hi.le.trans (Finset.single_le_sum
    (f := fun i => scale M j*(inputs Λ).real {ω | scale M j < Y i ω})
    (fun _ _ => mul_nonneg (hm.le.trans (scale_ge hm j)) measureReal_nonneg) (Finset.mem_univ i))

theorem Rigid.menu (h : Rigid g D C) (hz : 0 < ζ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ R ≥ (1:ℝ), ∀ K : ℝ, ∀ M > (0:ℝ), ∀ η > (0:ℝ),
      ∀ᶠ n in (U : Filter ℕ), ∀ Y : Fin g.rows → Inputs → ℝ,
        (∀ u, Small (C n).Λ (Y u) K) →
        ∃ A ≥ M, mean g (C n) A (R*A) ≤ ζ ∧
          ∀ u, A*(inputs (C n).Λ).real {ω | A < Y u ω} ≤ η := by
  obtain ⟨R,hr,he⟩ := h.clip hz hU
  refine ⟨R,hr,?_⟩
  intro K M hm η hη
  obtain ⟨d,hd⟩ := exists_nat_gt ((g.rows:ℝ)*(2*K)/η)
  have hf : ∀ᶠ n in (U : Filter ℕ), ∀ j : Fin d,
      mean g (C n) (scale M j) (R*scale M j) ≤ ζ :=
    eventually_all.mpr (fun j => he _ (hm.trans_le (scale_ge hm j)) _ le_rfl)
  filter_upwards [hf] with n hn
  intro Y hy
  obtain ⟨j,hj,hj'⟩ := level_choice (d := d) (η := η) Y hm hy (by
    rw [Fintype.card_fin]
    exact (div_lt_iff₀ hη).mp hd)
  exact ⟨scale M j,scale_ge hm j,hn ⟨j,hj⟩,hj'⟩

theorem choose_phase (g : Grid) (c : Setup) (A B : ℝ) (h : mean g c A B ≤ ζ) :
    ∃ u : Fin g.rows, ∫ ω, edge g c 0 u A B ω ∂inputs c.Λ ≤ ζ := by
  let : NeZero g.rows := ⟨g.rows_pos.ne'⟩
  by_contra! he
  rw [mean,div_le_iff₀ (Nat.cast_pos.mpr g.rows_pos)] at h
  have ht := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin g.rows))
    (fun u _ => he u)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] at ht
  exact ht.not_ge h

end
end KPZ.Sharp
