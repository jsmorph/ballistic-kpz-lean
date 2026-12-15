module

public import KPZ.SlabGraph.Control

@[expose] public section

namespace KPZ.SlabGraph

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields BoxBounds Comparison.Endpoint
noncomputable section

variable {n s : ℕ} {a b A u v C D K q δ ε : ℝ} {x y : ℤ}

open Barrier
variable {m : ℕ} {ω : Slice}

open MarkedRows
variable {h z : ℤ}

variable {d : Fin n → ℤ}

open Response

def average (n s m : ℕ) (a b M : ℝ) (x : ℤ) (ω : Sample n) :=
  (∑ j ∈ Finset.range (⌊M * widthAt s a⌋₊+1), value n s m a b j x ω) /
    (⌊M * widthAt s a⌋₊+1:ℝ)

private theorem variance_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (F i))
    (h : ∀ i, NormBound μ (fun ω => F i ω - ∫ v, F i v ∂μ) 2 K) (k : ℕ) :
    variance (fun ω => (∑ i ∈ Finset.range (k+1), F i ω) / (k+1:ℝ)) μ ≤ K^2 := by
  have aux (j : ℕ) : NormBound μ (fun ω =>
      (∑ i ∈ Finset.range j, F i ω) - ∑ i ∈ Finset.range j, ∫ v, F i v ∂μ) 2 (j*K) := by
    induction j with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty,sub_zero,Nat.cast_zero,zero_mul]
      exact ⟨memLp_const 0,(lpNorm_zero _ _).le⟩
    | succ j ih =>
      simp only [Finset.sum_range_succ,add_sub_add_comm,Nat.cast_succ,add_mul,one_mul]
      exact ih.add (h j) (by norm_num)
  have hl := aux (k+1)
  have ha : AEStronglyMeasurable (fun ω => ∑ i ∈ Finset.range (k+1), F i ω) μ :=
    (by fun_prop : Measurable (fun ω => ∑ i ∈ Finset.range (k+1), F i ω)).aestronglyMeasurable
  simp only [div_eq_mul_inv,variance_mul_const]
  rw [← variance_sub_const ha (∑ i ∈ Finset.range (k+1), ∫ v, F i v ∂μ)]
  have hv := variance_le_expectation_sq hl.finite.aestronglyMeasurable
  rw [pow_two] at hv
  have hc := hv.trans ((le_abs_self _).trans ((hl.mul hl).mean le_rfl))
  apply (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq
  rw [Nat.cast_add,Nat.cast_one]
  field_simp

theorem direction {ρ : ℝ} (hρ : ρ ≤ 1/4) (hρ' : ρ ≤ b) (hb : 0 < b)
    (ha : Scale A s a) (hn : 1 ≤ n) (hx : |(x:ℝ)|/((n:ℝ)*s) ≤ ρ*width (a/s)/4) :
    Direction n s a b x := by
  have hs := zero_lt_one.trans_le ha.base
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : |(x:ℝ)| ≤ n * (ρ * widthAt s a/4) := calc
    _ ≤ ρ*width (a/s)/4*(n*s) := (div_le_iff₀ (mul_pos hp hs)).mp hx
    _ = _ := by unfold widthAt; ring
  constructor
  · apply h.trans
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith only [mul_le_mul_of_nonneg_right hρ ha.width_pos.le]
  · apply h.trans
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith only [mul_le_mul_of_nonneg_right hρ' ha.width_pos.le,
      mul_le_mul_of_nonneg_left ha.width_le hb.le,mul_pos hb hs]

def centeredValue (n s m : ℕ) (a b : ℝ) (h x : ℤ) (ω : Sample n) :=
  value n s m a b h x ω - ∫ v, value n s m a b h x v ∂grid s n

theorem comparison {L : ℝ} (hA : 1 ≤ A) (hb : 0 < b) (hb' : b < 1)
    (hq : 8 ≤ q) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ s : ℕ in atTop, ∀ m, 20*s ≤ m →
      ∀ a, Scale A s a → CenteredEstimate s a b q L → ∀ n : ℕ, 1 ≤ n →
      ∀ x, Direction n s a b x →
        (∀ h : ℤ, Integrable (value n s m a b h x) (grid s n) ∧
          ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → NormBound (grid s n) (centeredValue n s m a b h x)
            p (C*p.toReal^(q-1)*√n)) ∧
        ∀ M : ℝ, variance (average n s m a b M x) (grid s n) / n ≤ δ := by
  obtain ⟨C,hC,ht⟩ := block_tail hA hb hb' hq hL
  obtain ⟨K,hK,hk⟩ := bounds_tail (by linarith : 1 ≤ 9*(C+11)) hq
  refine ⟨_,fluctuation_pos hq hC hK,?_⟩
  intro δ hδ
  have hg := gain_pos hq hC hK
  let ε := min (1/2) (√δ/gain q C K)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1/2 := min_le_left _ _
  filter_upwards [ht ε he,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (width_large 16),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2/b))]
      with s h₁ h₂ h₃ m hm a ha hest n hn x hx
  have hs := zero_lt_one.trans_le ha.base
  have hp := prices hC hq ha.pos he hs hb' ((div_le_iff₀' hb).mp h₃) (h₂ A a ha) hn hx m
  have hc (h : ℤ) : Controlled (fun _ : Fin n => clocks s) (marks s m a b q ε C h) q K :=
    hk hn (marks_spec h (h₁ m hm a ha hest h) n)
  have hw (h : ℤ) := (hp h).moments hC hK hq hn he he' (measurable_value _ _ _ _ _ _ _) (hc h)
  refine ⟨fun h => ⟨(hp h).integrable hC hK hn (measurable_value _ _ _ _ _ _ _) (hc h),
    (hw h).1⟩,?_⟩
  intro M
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ hn']
  apply (variance_mean (F := fun i => value n s m a b i x) (μ := grid s n)
    (fun i => measurable_value _ _ _ _ _ _ _) (fun i => (hw i).2) ⌊M * widthAt s a⌋₊).trans
  rw [mul_pow,sq_sqrt hn'.le]
  apply mul_le_mul_of_nonneg_right _ hn'.le
  apply (pow_le_pow_left₀ (mul_pos hg he).le ((le_div_iff₀' hg).mp
    (min_le_right (1/2) (√δ/gain q C K))) 2).trans_eq
  exact sq_sqrt hδ.le

end

end KPZ.SlabGraph
