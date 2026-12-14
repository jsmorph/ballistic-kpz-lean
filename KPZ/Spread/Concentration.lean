module

public import KPZ.Spread.Radius

@[expose] public section

namespace KPZ.Spread

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

variable {c B κ C : ℝ} {t : ℝ≥0}

theorem dual_event (t : ℝ≥0) (P : ℕ → Prop) :
    (clocks t).real {ω | P (height 0 ω)} = (clocks t).real {ω | P (seed 0 ω)} := by
  have hp : MeasurableSet {k | P k} := .of_discrete
  exact congrArg ENNReal.toReal ((Measure.map_apply (measurable_height 0) hp).symm.trans
    ((congrArg (fun μ : Measure ℕ => μ {k | P k}) (duality t 0)).trans
      (Measure.map_apply (measurable_seed 0) hp)))

theorem height_atom (hk : κ ≤ 1) (ht : 1 ≤ (t:ℝ)) (k : ℕ) :
    (clocks t).real {ω | height 0 ω = k} ≤
      2*(t:ℝ)^(-κ/2) + (clocks t).real (unconfined (radius κ t)) := by
  let D := window 0 (radius κ t)
  let A := {r : History | best r 0 = k}
  have hm : (clocks t).real {ω | best (ω D) 0 = k} ≤ 2*(t:ℝ)^(-κ/2) :=
    ((clocks_in t D).measureReal_preimage
      (s := A) MeasurableSet.of_discrete.nullMeasurableSet).le.trans (radius_atom hk ht k)
  rw [dual_event t (fun n => n = k)]
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add hm le_rfl))
  refine measureReal_mono ?_
  intro ω h
  by_cases he : best (ω D) 0 = seed 0 ω
  · exact Or.inl (he.trans h)
  exact Or.inr he

theorem atom_decay (hc : 0 < c) (hb : 2 ≤ B) (hk : 0 < κ) (hk' : κ < 1/(2*B))
    (h : ∀ u : ℝ, |u| ≤ 1 → c*|u|^B ≤ loss u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ k : ℕ,
      (clocks t).real {ω | height 0 ω = k} ≤ C*(t:ℝ)^(-κ/2) := by
  have hb' : 0 < B := by linarith
  have hl : κ ≤ 1 := hk'.le.trans ((div_le_one (by positivity)).mpr (by linarith))
  obtain ⟨D,A,hD,hA,hu⟩ := unconfined_tail
  refine ⟨2+A,by positivity,?_⟩
  filter_upwards [hu,radius_gap hc hb' hk hk' h hD,eventually_ge_atTop 1] with t hf hg ht k
  have ht' : (1:ℝ) ≤ t := ht
  have hh := height_atom hl ht' k
  rw [add_mul]
  apply hh.trans
  apply add_le_add le_rfl
  apply (hf _ hg).trans
  rw [div_eq_mul_inv,← rpow_neg_one]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ht' (by linarith)) hA.le

theorem all_times {κ : ℝ} (hk : 0 < κ)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ k : ℕ,
      (clocks t).real {ω | height 0 ω = k} ≤ C*(t:ℝ)^(-κ/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 2 ≤ (t:ℝ) → ∀ k : ℕ,
      (clocks t).real {ω | height 0 ω = k} ≤ C*(t:ℝ)^(-κ/2) := by
  obtain ⟨C,hC,hh⟩ := h
  obtain ⟨T,hT⟩ := eventually_atTop.mp hh
  refine ⟨max C ((T:ℝ)^(κ/2)),lt_max_of_lt_left hC,fun t ht k => ?_⟩
  rcases le_total T t with h₁|h₁
  · exact (hT t h₁ k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  apply le_trans measureReal_le_one
  have hp : (0:ℝ) < t := by linarith
  rw [neg_div,rpow_neg hp.le,← div_eq_mul_inv,one_le_div (by positivity)]
  exact le_max_of_le_right (rpow_le_rpow hp.le h₁ (by positivity))

def Concentration (κ C : ℝ) : Prop :=
  ∀ t : ℝ≥0, 2 ≤ (t:ℝ) → ∀ z r : ℝ, 0 ≤ r →
    (clocks t).real {ω | z ≤ (height 0 ω:ℝ) ∧ (height 0 ω:ℝ) ≤ z+r} ≤
      C*(1+r)*(t:ℝ)^(-κ/2)

theorem intervals (hC : 0 < C) (h : ∀ t : ℝ≥0, 2 ≤ (t:ℝ) → ∀ k : ℕ,
    (clocks t).real {ω | height 0 ω = k} ≤ C*(t:ℝ)^(-κ/2)) : Concentration κ C := by
  intro t ht z r hr
  let A (i : ℕ) := {ω | height 0 ω = ⌈z⌉₊ + i}
  have hs : {ω | z ≤ (height 0 ω:ℝ) ∧ (height 0 ω:ℝ) ≤ z+r} ⊆
      ⋃ i ∈ Finset.range (⌊r⌋₊+1), A i := by
    rintro ω ⟨h₁,h₂⟩
    have hl := Nat.ceil_le.mpr h₁
    refine Set.mem_iUnion₂.mpr ⟨height 0 ω - ⌈z⌉₊,?_,(Nat.add_sub_of_le hl).symm⟩
    rw [Finset.mem_range,Nat.lt_succ_iff]
    apply Nat.le_floor
    rw [Nat.cast_sub hl]
    linarith [Nat.le_ceil z]
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_sum fun i _ => h t ht (⌈z⌉₊+i)).trans
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_add,Nat.cast_one]
  have h₀ : (⌊r⌋₊:ℝ)+1 ≤ 1+r := by linarith [Nat.floor_le hr]
  exact (mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ C*(t:ℝ)^(-κ/2))).trans_eq (by ring)

end
end KPZ.Spread
