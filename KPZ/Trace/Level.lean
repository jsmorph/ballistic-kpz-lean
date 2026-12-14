module

public import KPZ.Lattice.Power

@[expose] public section

namespace KPZ.Trace

open MeasureTheory Real Set Penalty KPZ.Lattice Filter
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {A r R : ℕ} {H δ M : ℝ}

def Frequent (μ : Measure Ω) (Z : Point → Ω → ℝ) (δ : ℝ) (r : ℕ) :=
  ∃ y, ((r:ℝ)^(-(1+δ)))^2 ≤ μ.real {ω | r ≤ Z y ω}

structure Cutoff (μ : Measure Ω) (Z : Point → Ω → ℝ) (A : ℕ) (H δ : ℝ) (r : ℕ) : Prop where
  selected : r = 0 ∨ A ≤ r ∧ (r:ℝ) ≤ H ∧ Frequent μ Z δ r
  rare : ∀ m : ℕ, A ≤ m → r < m → (m:ℝ) ≤ H → ¬Frequent μ Z δ m

omit [IsProbabilityMeasure μ] in
theorem exists_cutoff (μ : Measure Ω) (Z : Point → Ω → ℝ) (A : ℕ) (H δ : ℝ) :
    ∃ r, Cutoff μ Z A H δ r := by
  classical
  let S := (Finset.range (⌊H⌋₊ + 1)).filter
    (fun m => A ≤ m ∧ (m:ℝ) ≤ H ∧ Frequent μ Z δ m)
  have hn : (insert 0 S).Nonempty := Finset.insert_nonempty _ _
  refine ⟨(insert 0 S).max' hn,?_,?_⟩
  · rcases Finset.mem_insert.mp ((insert 0 S).max'_mem hn) with he | he
    · exact Or.inl he
    exact Or.inr (Finset.mem_filter.mp he).2
  intro m hm hr hu hf
  have h : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_floor hu)),hm,hu,hf⟩
  exact hr.not_ge (Finset.le_max' _ m (Finset.mem_insert_of_mem h))

def omitted (A r : ℕ) (H x : ℝ) := if A ≤ x ∧ 2*(r:ℝ) < x ∧ x ≤ H then x else 0

theorem measurable_omitted (A r : ℕ) (H : ℝ) : Measurable (omitted A r H) :=
  Measurable.ite (measurableSet_Ici.inter (measurableSet_Ioc)) measurable_id measurable_const

theorem omitted_nonneg (A r : ℕ) (H x : ℝ) : 0 ≤ omitted A r H x := by
  unfold omitted
  split
  next h => exact (Nat.cast_nonneg A).trans h.1
  exact le_rfl

theorem Cutoff.omitted_bound (h : Cutoff μ Z A H δ r) (ha : 0 < A) (hd : 0 < δ)
    (u : ℝ) (hu : 0 < u) (y : Point) :
    μ.real (above (fun z => omitted A r H ∘ Z z) u y) ≤
      ((max (A:ℝ) u / 2)^(-(1+δ)))^2 := by
  let v := max (max (A:ℝ) u) (2*r)
  have hA : (A:ℝ) ≤ v := le_max_of_le_left (le_max_left _ _)
  let m := ⌊v⌋₊
  have hm : A ≤ m := Nat.le_floor hA
  have hmr : r < m := by
    by_cases he : r = 0
    · omega
    have : 2*r ≤ m := Nat.le_floor (by push_cast; exact le_max_right _ _)
    omega
  let E := above (fun z => omitted A r H ∘ Z z) u y
  have he : E ⊆ {ω | m ≤ Z y ω ∧ Z y ω ≤ H} := by
    intro ω hω
    change u < omitted A r H (Z y ω) at hω
    unfold omitted at hω
    split at hω
    next hx =>
      exact ⟨(Nat.floor_le ((Nat.cast_nonneg A).trans hA)).trans
        (max_le (max_le hx.1 hω.le) hx.2.1.le),hx.2.2⟩
    exact absurd hω hu.not_gt
  change μ.real E ≤ _
  rcases E.eq_empty_or_nonempty with hE | ⟨ω,hω⟩
  · rw [hE, measureReal_empty]
    exact sq_nonneg _
  have hH : (m:ℝ) ≤ H := (he hω).1.trans (he hω).2
  have hv : μ.real {ω | m ≤ Z y ω} < ((m:ℝ)^(-(1+δ)))^2 :=
    lt_of_not_ge (fun hv => h.rare m hm hmr hH ⟨y,hv⟩)
  have hb : max (A:ℝ) u / 2 ≤ m := by
    have h₁ : (1:ℝ) ≤ m := by exact_mod_cast ha.trans_le hm
    have h₂ : v < m+1 := Nat.lt_floor_add_one _
    linarith only [h₁,h₂,show max (A:ℝ) u ≤ v from le_max_left _ _]
  have hsub : E ⊆ {ω | m ≤ Z y ω} := fun _ hw => (he hw).1
  exact (measureReal_mono hsub).trans (hv.le.trans (pow_le_pow_left₀ (by positivity)
    (rpow_le_rpow_of_nonpos (by positivity) hb (by linarith only [hd])) _))

end
end KPZ.Trace
