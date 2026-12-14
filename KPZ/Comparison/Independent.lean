module

public import KPZ.Comparison.Rounding

@[expose] public section

namespace KPZ.Comparison

open Filter MeasureTheory ProbabilityTheory Penalty KPZ.Lattice
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Point → Ω → ℝ} {K C D M T : ℝ} {n : ℕ} {S : Finset Point} {ν : Measure (Level n)}

omit [IsProbabilityMeasure μ] in
theorem greedy_stationary (hZ : ∀ y, Measurable (Z y))
    (hi : iIndepFun Z μ) (he : ∀ x y, μ.map (Z x) = μ.map (Z y)) (z : Point) (L : ℕ)
    (a : Point) :
    ∫ ω, greedy z L (fun y => Z (y+a) ω) ∂μ = ∫ ω, greedy z L (fun y => Z y ω) ∂μ := by
  have hm : Measurable (fun ω y => Z y ω) := Measurable.of_eval hZ
  have hm' : Measurable (fun ω y => Z (y+a) ω) := Measurable.of_eval (fun _ => hZ _)
  have hg : Measurable (greedy z L) := measurable_maximum
    (Z := fun y (f : Point → ℝ) => f y) (fun y _ => measurable_pi_apply y) z L
  have hi' := hi.precomp (add_left_injective a)
  rw [← integral_map hm'.aemeasurable hg.aestronglyMeasurable,
    ← integral_map hm.aemeasurable hg.aestronglyMeasurable,
    hi'.map_fun_eq_infinitePi_map (fun _ => hZ _),hi.map_fun_eq_infinitePi_map hZ,
    funext (fun y => he (y+a) y)]

variable [IsProbabilityMeasure ν]

theorem directed_real (hZ : ∀ y, Measurable (Z y))
    (hn : ∀ y ω, 0 ≤ Z y ω) (hb : ∀ y ω, Z y ω ≤ M)
    (hk : 0 < K) (hm : M/K ≤ 2^n)
    (hs : ∀ S : Finset Point, MeasurePreserving (sample Z n K S) μ (copies S ν))
    (m : ℕ) : directed ν m ≤ (∫ ω, upRight m (fun y => Z y ω) ∂μ)/K := by
  have h := hs (square m)
  let f (v : square m → Level n) := upRight m (field v)
  have hf : Measurable f := Measurable.of_discrete
  have hg (y : Point) : Integrable (Z y) μ :=
    (integrable_const M).mono_nonneg (hZ y).aestronglyMeasurable
      (Eventually.of_forall (hn y)) (Eventually.of_forall (hb y))
  change (∫ x, f x ∂copies (square m) ν) ≤ _
  rw [← h.map_eq,integral_map h.aemeasurable hf.aestronglyMeasurable,← integral_div]
  exact integral_mono ((h.integrable_comp hf.aestronglyMeasurable).mpr Integrable.of_finite)
    ((integrable_upRight hZ hg m).div_const K) (sample_upRight hn hb hk hm m)

theorem greedy_real (hZ : ∀ y, Measurable (Z y))
    (hn : ∀ y ω, 0 ≤ Z y ω) (hb : ∀ y ω, Z y ω ≤ M)
    (hk : 0 < K) (hm : M/K ≤ 2^n)
    (hs : ∀ S : Finset Point, MeasurePreserving (sample Z n K S) μ (copies S ν))
    (h : Layers n T ν) (ht : T ≤ 1) (z : Point) (L : ℕ) :
    ∫ ω, greedy z L (fun y => Z y ω) ∂μ ≤ 5*K*L + 2*K*2^n := by
  let g (v : ball z L → Level n) := greedy z L (field v)
  have hu : ∫ x, g x ∂copies (ball z L) ν ≤ (1+T)*L + (2^n-1) := h.upper ht z L
  have hv := hs (ball z L)
  have hg : Measurable g := Measurable.of_discrete
  rw [← hv.map_eq,integral_map hv.aemeasurable hg.aestronglyMeasurable] at hu
  have hi : Integrable (fun x => g (sample Z n K (ball z L) x)) μ :=
    (hv.integrable_comp hg.aestronglyMeasurable).mpr Integrable.of_finite
  have he := integral_mono ((greedy_integrable hZ hb z L).div_const K)
    ((hi.const_mul (2:ℝ)).add (integrable_const ((L:ℝ)+1))) (sample_greedy hn hb hk hm z L)
  simp only [Pi.add_apply] at he
  rw [integral_div,integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at he
  have hh : (∫ ω, greedy z L (fun y => Z y ω) ∂μ)/K ≤ 5*L + 2*2^n := by
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) L)]
  linarith [(div_le_iff₀ hk).mp hh]

theorem greedy_bound (hZ : ∀ y, Measurable (Z y))
    (hn : ∀ y ω, 0 ≤ Z y ω) (hb : ∀ y ω, Z y ω ≤ M)
    (hi : iIndepFun Z μ) (he : ∀ x y, μ.map (Z x) = μ.map (Z y))
    (hc : 0 < C)
    (hu : ∀ᶠ m : ℕ in atTop, ∫ ω, upRight m (fun y => Z y ω) ∂μ ≤ C*m+D)
    (z : Point) (L : ℕ) :
    ∫ ω, greedy z L (fun y => Z y ω) ∂μ ≤ 1048576*C*(4*L+1) := by
  let K := 131072*C
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨n,hm⟩ := pow_unbounded_of_one_lt (M/K) (by norm_num : (1:ℝ) < 2)
  obtain ⟨ν,hν,hs⟩ := sample_law hZ hi he n K
  obtain ⟨T,h⟩ := exists_layers ν
  have ht : T < 1 := by
    apply h.small (A := C/K) (D := D/K)
    · rw [div_lt_iff₀ hk]
      unfold K
      linarith
    filter_upwards [hu] with m hu
    apply (directed_real hZ hn hb hk hm.le hs m).trans
    apply (div_le_div_of_nonneg_right hu hk.le).trans
    exact le_of_eq (by ring)
  refine remove_offset Z z (D := 2*K*2^n) (fun l a => ?_)
    (greedy_stationary hZ hi he z) (Eventually.of_forall fun l => ?_) L
  · exact greedy_integrable (Z := fun y => Z (y+a)) (fun _ => hZ _) (fun _ => hb _) _ _
  apply (greedy_real hZ hn hb hk hm.le hs h ht.le z l).trans
  apply add_le_add _ le_rfl
  exact mul_le_mul_of_nonneg_right (by unfold K; linarith) (Nat.cast_nonneg l)

end
end KPZ.Comparison
