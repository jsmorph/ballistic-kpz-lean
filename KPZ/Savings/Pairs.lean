module

public import KPZ.Savings.Pack

@[expose] public section

namespace KPZ.Savings

open Penalty Comparison Junction KPZ.Lattice
noncomputable section

open MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {D L : ℕ} {k z : Point} {A B M : ℝ}

theorem group_independent {ι : Type*} {S : ι → Set Point}
    (hi : iIndepFun Z μ) (hm : ∀ x, Measurable (Z x))
    (hd : Pairwise (fun i j => Disjoint (S i) (S j))) :
    iIndepFun (fun i ω (x : S i) => Z x ω) μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s E
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hnot ih =>
    intro he
    have he' (j : ι) (hj : j ∈ s) := he j (Finset.mem_insert_of_mem hj)
    let U := ⋃ j : s, S j.val
    have hd' : Disjoint (S i) U :=
      Set.disjoint_iUnion_right.mpr fun j => hd (by rintro rfl; exact hnot j.property)
    let g (j : s) (v : U → ℝ) (x : S j.val) := v ⟨x,Set.mem_iUnion.mpr ⟨j,x.property⟩⟩
    let F := ⋂ j : s, g j ⁻¹' E j.val
    have hf : MeasurableSet F := MeasurableSet.iInter fun j =>
      (he' _ j.property).preimage (Measurable.of_eval fun _ => measurable_pi_apply _)
    have ht : (fun ω (x : U) => Z x ω) ⁻¹' F =
        ⋂ j ∈ s, (fun ω (x : S j) => Z x ω) ⁻¹' E j := by
      unfold F
      rw [Set.preimage_iInter,Set.iInter_subtype]
      rfl
    rw [Finset.set_biInter_insert,Finset.prod_insert hnot,← ih he',← ht]
    exact (hi.indepFun_set _ _ hd' hm).measure_inter_preimage_eq_mul _ _
      (he i (Finset.mem_insert_self _ _)) hf

def pair (k : Point) (Z : Point → Ω → ℝ) (x : Point) (ω : Ω) := min (Z x ω) (Z (x+k) ω)

omit [IsProbabilityMeasure μ] in
theorem pair_measurable (hm : ∀ x, Measurable (Z x)) (k x : Point) :
    Measurable (pair k Z x) := (hm x).min (hm _)

theorem pair_range (hi : iIndepFun Z μ) (hm : ∀ x, Measurable (Z x)) (hk : distance 0 k ≤ D) :
    RangeBound μ (pair k Z) D := by
  intro s hs
  let S (x : s) : Set Point := {x.val,x.val+k}
  have hd : Pairwise fun x y => Disjoint (S x) (S y) := by
    intro x y hxy
    have ht := hs x.property y.property (fun h => hxy (Subtype.ext h))
    rw [Set.disjoint_left]
    intro i hx hy
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    have h₁ (p : Point) : distance p (p+k) ≤ D := by
      simpa [distance] using hk
    have h₂ (p : Point) : distance (p+k) p ≤ D := by
      simpa [distance] using hk
    apply ht.not_ge
    rcases hx with rfl | rfl <;> rcases hy with hy | hy
    · rw [hy]; simp [distance]
    · rw [hy]; exact h₂ _
    · rw [← hy]; exact h₁ _
    rw [add_right_cancel hy]
    simp [distance]
  let g (x : s) (v : S x → ℝ) := min (v ⟨x.val,by simp [S]⟩) (v ⟨x.val+k,by simp [S]⟩)
  exact (group_independent hi hm hd).comp g fun _ =>
    (measurable_pi_apply _).min (measurable_pi_apply _)

omit [IsProbabilityMeasure μ] in
theorem pair_tail (hi : iIndepFun Z μ) (hk : k ≠ 0)
    (ht : ∀ x u, 0 < u → μ.real {ω | u ≤ Z x ω} ≤ M/u^2)
    (x : Point) (u : ℝ) (hu : 0 < u) :
    μ.real {ω | u ≤ pair k Z x ω} ≤ M^2/u^4 := by
  have he : x ≠ x+k := by simpa using hk
  have h := (hi.indepFun he).measure_inter_preimage_eq_mul
    (Set.Ici u) (Set.Ici u) measurableSet_Ici measurableSet_Ici
  have he' : {ω | u ≤ pair k Z x ω} = Z x ⁻¹' Set.Ici u ∩ Z (x+k) ⁻¹' Set.Ici u := by
    ext ω
    simp [pair]
  rw [he',Measure.real,h,ENNReal.toReal_mul]
  have hn : 0 ≤ M/u^2 := measureReal_nonneg.trans (ht x u hu)
  apply (mul_le_mul (ht x u hu) (ht (x+k) u hu) measureReal_nonneg hn).trans
  exact le_of_eq (by ring)

theorem pair_sparse (hi : iIndepFun Z μ) (hm : ∀ x, Measurable (Z x))
    (hk : distance 0 k ≤ D) (hne : k ≠ 0)
    (ht : ∀ x u, 0 < u → μ.real {ω | u ≤ Z x ω} ≤ M/u^2)
    (hA : 0 < A) (z : Point) (L : ℕ) :
    Integrable (fun ω => bestList z L 1 (fun y => Lattice.high A (pair k Z y ω))) μ ∧
    ∫ ω, bestList z L 1 (fun y => Lattice.high A (pair k Z y ω)) ∂μ ≤
      48*(D+1:ℝ)^2*(L+1)*|M|/A := by
  simpa only [Nat.cast_one,mul_one,Real.sqrt_sq_eq_abs,pow_one] using
    (pair_range hi hm hk).sparse_high (pair_measurable hm k) (sq_nonneg M) hA
      (by decide : 0 < 1) (pair_tail hi hne ht) z L 1

theorem pair_eventual (hi : iIndepFun Z μ) (hm : ∀ x, Measurable (Z x))
    (hb : ∀ y ω, Z y ω ≤ B) (hk : distance 0 k ≤ D) (hne : k ≠ 0)
    (ht : ∀ x u, 0 < u → μ.real {ω | u ≤ Z x ω} ≤ M/u^2)
    (hA : 0 < A) (z : Point) :
    ∀ᵐ ω ∂μ, ∀ᶠ L : ℕ in atTop,
      bestList z L 1 (fun y => Lattice.high A (pair k Z y ω)) ≤
        (96*(D+1:ℝ)^2*|M|+1)*(L+1)/A := by
  have hp := pair_tail hi hne ht
  obtain ⟨hi',hu⟩ := power_tail (sq_nonneg M) hA (by decide : 0 < 1) (high_tail hA hp)
  have hh (y ω) : Lattice.high A (pair k Z y ω) ∈ Set.Icc 0 |B| := by
    refine ⟨high_nonneg hA.le _,?_⟩
    unfold Lattice.high
    split
    · exact ((min_le_left _ _).trans (hb y ω)).trans (le_abs_self _)
    exact abs_nonneg _
  have he := ((pair_range hi hm hk).high A).eventual_sparse
    (fun y => (high_measurable A).comp (pair_measurable hm k y)) hh hi'
    (by positivity : 0 < 1/A) z 1
  rw [Real.sqrt_sq_eq_abs,pow_one] at hu
  filter_upwards [he] with ω he
  filter_upwards [he] with L h
  apply h.trans
  rw [Nat.cast_one,mul_one]
  apply le_trans (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity)) le_rfl) (by positivity))
  exact le_of_eq (by ring)

end
end KPZ.Savings
