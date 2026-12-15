module

public import KPZ.Offers.Moments

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

variable {ι : Type*} {G : Finset ι} {P : ι → Probe n}
    {F H : Sequence n → ℝ} {O : ι → Set (Sequence n)}

theorem signal_rise {f l z : ℝ} (h : l ≤ f) (hA : 0 < A) (hM : 0 < M)
    (hm : 1 ≤ m) :
    z * rise A f l ≤ A*M*((if l < f then (1:ℝ) else 0)+z^(2*m)/M^(2*m)) := by
  have hc := rise_bounds hA.le h
  have h₀ : 0 ≤ z^(2*m) := by rw [pow_mul]; positivity
  split_ifs with hl
  · apply (mul_le_mul_of_nonneg_right (le_max_left z M) hc.1).trans
    apply (mul_le_mul_of_nonneg_left hc.2 (hM.le.trans (le_max_right _ _))).trans
    rw [mul_comm _ A,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hA.le
    refine max_le ?_ (le_mul_of_one_le_right hM.le (le_add_of_nonneg_right (by positivity)))
    rw [← div_pow,← div_le_iff₀' hM]
    rcases le_total (z/M) 1 with hh|hh
    · rw [div_pow]
      exact hh.trans (le_add_of_nonneg_right (by positivity))
    exact (le_self_pow₀ hh (by omega : 2*m ≠ 0)).trans (le_add_of_nonneg_left zero_le_one)
  have he := h.antisymm (not_lt.mp hl)
  subst f
  rw [rise,min_eq_left (le_add_of_nonneg_right hA.le),sub_self,mul_zero]
  positivity

theorem rise_integral (hA : 0 < A) (hM : 0 < M) (hm : 1 ≤ m) (hf : ∀ r, H r ≤ F r)
    (hc : ∀ i ∈ G, Panel B t A F H (P i).panel (P i).event (O i)) :
    (∑ i ∈ G, ∫ r, Probe.signal B t (P i) r * rise A (F r) (H r) ∂Ramp.law B t n) ≤
      A*M*((Ramp.law B t n).real {r | H r < F r} +
      (∫ r, (total B t G P r)^(2*m) ∂Ramp.law B t n)/M^(2*m)) := by
  let R r := rise A (F r) (H r)
  let E := {r | H r < F r}
  have hE : Integrable (hit E) (Ramp.law B t n) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (hit_bounds _ _).1]; exact (hit_bounds _ _).2)
  have hi := (power_int B t G P (2*m)).div_const (M^(2*m))
  have hi' (i : ι) (h : i ∈ G) :
      Integrable (fun r => Probe.signal B t (P i) r * R r) (Ramp.law B t n) :=
    (hc i h).integrable
  rw [← integral_finsetSum _ hi',←hit_mean (E := E) (Set.to_countable E).measurableSet,
    ←integral_div,←integral_add hE hi,←integral_const_mul]
  apply integral_mono (integrable_finsetSum _ hi') ((hE.add hi).const_mul _)
  intro r
  simp only [Pi.add_apply]
  rw [← Finset.sum_mul]
  simpa only [total,E,R,hit,Set.indicator,Set.mem_ofPred_eq,Pi.one_apply] using
    signal_rise (hf r) hA hM hm (z := total B t G P r)

theorem frequent_lower (hA : 0 < A) (hp : 0 < p)
    (hs : ∀ i ∈ G, (P i).region ⊆ B)
    (ht : ∀ i ∈ G, p ≤ (historyLaw (P i).region t).real (P i).success)
    (hc : ∀ i ∈ G, Panel B t A F H (P i).panel (P i).event (O i)) :
    p*(A/2)*(n/2:ℝ)*(Ramp.law B t n).real (Frequent n G O) ≤
      ∑ i ∈ G, ∫ r, Probe.signal B t (P i) r * rise A (F r) (H r) ∂Ramp.law B t n := by
  let Z := Ramp.law B t n
  let H' := Frequent n G O
  have hi (E : Set (Sequence n)) : Integrable (hit E) Z :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (hit_bounds E r).1]; exact (hit_bounds E r).2)
  have h : (∫ r, (n:ℝ)/2 * hit H' r ∂Z) ≤ ∫ r, ∑ i ∈ G, hit (O i) r ∂Z := by
    apply integral_mono ((hi _).const_mul _) (integrable_finsetSum _ (fun _ _ => hi _))
    intro r
    dsimp only
    by_cases hr : r ∈ H'
    · rw [show hit H' r = 1 from Set.indicator_of_mem hr _,mul_one]
      obtain ⟨T,hT,ht,hh⟩ := hr
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hT
        (fun _ _ _ => (hit_bounds _ _).1))
      rw [Finset.sum_congr rfl (fun i hi => show hit (O i) r = 1 from
        Set.indicator_of_mem (hh i hi) _),Finset.sum_const,nsmul_eq_mul,mul_one]
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
      exact_mod_cast ht
    rw [show hit H' r = 0 from Set.indicator_of_notMem hr _,mul_zero]
    exact Finset.sum_nonneg fun _ _ => (hit_bounds _ _).1
  rw [integral_const_mul,integral_finsetSum _ (fun _ _ => hi _)] at h
  simp only [hit_mean (Set.to_countable _).measurableSet] at h
  rw [mul_assoc (p*(A/2))]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i h'
  apply le_trans _ (hc i h').covariance
  rw [Probe.probability (hs i h')]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ht i h')
    (half_pos hA).le) measureReal_nonneg

theorem weighted (hD : 1 ≤ D) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) (B : Box) (t : ℝ≥0) (n : ℕ) (G : Finset ι) (P : ι → Probe n)
      (o : ι → Set (Sequence n)) (A p X : ℝ) (F H : Sequence n → ℝ),
      0 < n → 0 < A → 0 < p → 0 < X → X^2 ≤ n → (G.card:ℝ) ≤ ((n:ℝ)/X^2)^2 →
      Overlap G P D → (∀ i ∈ G, (P i).region ⊆ B) →
      (∀ i ∈ G, p ≤ (historyLaw (P i).region t).real (P i).success) →
      (∀ i ∈ G, Panel B t A F H (P i).panel (P i).event (o i)) → (∀ r, H r ≤ F r) →
      (Ramp.law B t n).real (Frequent n G o) ≤
        4/(p*X)*((Ramp.law B t n).real {r | H r < F r}+C/X^(2*m)) := by
  obtain ⟨C,hC,h⟩ := signal_moment hD m
  refine ⟨C,hC,?_⟩
  intro ι B t n G P o A p X F H hn hA hp hX hx hG ho hs ht hc hf
  have h₁ := (frequent_lower hA hp hs ht hc).trans
    (rise_integral hA (by positivity : 0 < (n:ℝ)/X) hm hf hc)
  have h₂ := h ι B t n G P ho hs _ ((one_le_div (by positivity)).mpr hx) hG
  have h₃ := div_le_div_of_nonneg_right h₂ (by positivity : 0 ≤ ((n:ℝ)/X)^(2*m))
  rw [show C*((n:ℝ)/X^2)^(2*m)/((n:ℝ)/X)^(2*m) = C/X^(2*m) by
    rw [sq X,div_mul_eq_div_div,div_pow];field_simp] at h₃
  apply le_of_mul_le_mul_left _ (show 0 < p*(A/2)*(n/2:ℝ) by positivity)
  exact (h₁.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₃)
    (by positivity))).trans_eq (by field_simp; norm_num)

end
end KPZ.Offers
