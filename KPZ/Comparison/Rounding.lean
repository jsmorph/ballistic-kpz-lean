module

public import KPZ.Comparison.Directed
public import KPZ.Comparison.Upper

@[expose] public section

namespace KPZ.Comparison

open Filter MeasureTheory ProbabilityTheory Penalty KPZ.Lattice
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Point → Ω → ℝ} {K C D M T : ℝ} {n : ℕ} {S : Finset Point} {ν : Measure (Level n)}

def sample (Z : Point → Ω → ℝ) (n : ℕ) (K : ℝ) (S : Finset Point)
    (ω : Ω) (y : S) := level n (Z y ω/K)

theorem sample_law (hZ : ∀ y, Measurable (Z y))
    (hi : iIndepFun Z μ) (he : ∀ x y, μ.map (Z x) = μ.map (Z y)) (n : ℕ) (K : ℝ) :
    ∃ ν : Measure (Level n), IsProbabilityMeasure ν ∧
      ∀ S : Finset Point, MeasurePreserving (sample Z n K S) μ (copies S ν) := by
  let g (x : ℝ) := level n (x/K)
  have hg : Measurable g := (level_measurable n).comp (measurable_id.div_const K)
  have hm (y : Point) := hg.comp (hZ y)
  refine ⟨μ.map (g ∘ Z 0),(Measure.isProbabilityMeasure_map_iff
    (hm 0).aemeasurable).mpr inferInstance,?_⟩
  intro S
  refine ⟨Measurable.of_eval (fun y => hm y),?_⟩
  have h : iIndepFun (fun y : S => g ∘ Z y) μ :=
    (hi.precomp (g := fun y : S => y.val) Subtype.val_injective).comp (fun _ => g) (fun _ => hg)
  apply (h.map_fun_eq_pi_map (fun y : S => (hm y).aemeasurable)).trans
  have h' (y : S) : μ.map (g ∘ Z y) = μ.map (g ∘ Z 0) := by
    rw [← Measure.map_map hg (hZ y),← Measure.map_map hg (hZ 0),he y 0]
  exact congrArg Measure.pi (funext h')

omit [MeasurableSpace Ω]

theorem sample_point (hn : ∀ y ω, 0 ≤ Z y ω) (hb : ∀ y ω, Z y ω ≤ M)
    (hk : 0 < K) (hm : M/K ≤ 2^n) {y : Point} (hy : y ∈ S) (ω : Ω) :
    field (sample Z n K S ω) y ≤ Z y ω/K ∧
      Z y ω/K ≤ 2*field (sample Z n K S ω) y+1 := by
  rw [field,dite_eq_left hy]
  exact rounding (div_nonneg (hn y ω) hk.le)
    ((div_le_div_of_nonneg_right (hb y ω) hk.le).trans hm)

theorem sample_upRight (hn : ∀ y ω, 0 ≤ Z y ω) (hb : ∀ y ω, Z y ω ≤ M)
    (hk : 0 < K) (hm : M/K ≤ 2^n) (m : ℕ) (ω : Ω) :
    upRight m (field (sample Z n K (square m) ω)) ≤ upRight m (fun y => Z y ω)/K := by
  refine upRight_le fun l hl => ?_
  apply le_trans _ (div_le_div_of_nonneg_right (hl.le_upRight _) hk.le)
  rw [← List.sum_toFinset _ hl.nodup,← List.sum_toFinset _ hl.nodup,Finset.sum_div]
  exact Finset.sum_le_sum fun i hi =>
    (sample_point hn hb hk hm (hl.1 i (List.mem_toFinset.mp hi)) ω).1

theorem sample_greedy (hn : ∀ y ω, 0 ≤ Z y ω) (hb : ∀ y ω, Z y ω ≤ M)
    (hk : 0 < K) (hm : M/K ≤ 2^n) (z : Point) (L : ℕ) (ω : Ω) :
    greedy z L (fun y => Z y ω)/K ≤
      2 * greedy z L (field (sample Z n K (ball z L) ω)) + (L+1) := by
  obtain ⟨R,hr,h,he⟩ := maximum_achieved (ball z L) z L (fun y => Z y ω)
  unfold greedy
  rw [he,Finset.sum_div]
  apply (Finset.sum_le_sum (fun y hy => (sample_point hn hb hk hm (hr hy) ω).2)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.le_maximum hr _) (by norm_num))
    (by exact_mod_cast h.card)

end
end KPZ.Comparison
