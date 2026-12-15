module

public import KPZ.Encounter.Move
public import KPZ.Encounter.Essential

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Intervals Calibration
open Response.Coordinates
open Response.Coordinates.Annulus

variable {J : Prizes} {N M L : ℝ≥0} {A D W : ℝ} {R : ℕ}

private theorem mesh (hM : 1 ≤ M) (hN : 2*(M:ℝ) ≤ N) (hL : L ≤ M) :
    ∃ G : Finset ℝ≥0, (G.card:ℝ) ≤ 2*((N:ℝ)/M) ∧
      (∀ b ∈ G, L ≤ b ∧ b+L ≤ N) ∧
      ∀ a : ℝ≥0, 3*(M:ℝ) ≤ a → (a:ℝ) ≤ N/2 →
        ∃ b ∈ G, (M:ℝ) ≤ a-b ∧ (a:ℝ)-b ≤ 2*M := by
  let V : Finset ℝ≥0 := (Finset.range (⌊(N:ℝ)/M⌋₊+1)).image fun j => ↑j*M
  let G := V.filter fun b => L ≤ b ∧ b+L ≤ N
  have hm := NNReal.coe_pos.mpr (zero_lt_one.trans_le hM)
  have hn : 1 ≤ (N:ℝ)/M := (one_le_div hm).mpr (by linarith)
  refine ⟨G,?_,fun b hb => (Finset.mem_filter.mp hb).2,?_⟩
  · apply (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans Finset.card_image_le)).trans
    rw [Finset.card_range,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (zero_le_one.trans hn),hn]
  intro a ha ha'
  let j := ⌊(a:ℝ)/M⌋₊ - 1
  have hj : j+1 = ⌊(a:ℝ)/M⌋₊ := Nat.sub_add_cancel (Nat.le_floor (by
    rw [Nat.cast_one,le_div_iff₀ hm]
    linarith only [ha,hm]))
  have hj' : j < ⌊(N:ℝ)/M⌋₊+1 := Nat.lt_succ_of_le ((Nat.sub_le _ _).trans
    (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hm.le)))
  have h₁ : ((j:ℝ)+1)*M ≤ a := (le_div_iff₀ hm).mp (by
    rw [← Nat.cast_add_one,hj]
    exact Nat.floor_le (by positivity))
  have h₂ : (a:ℝ) ≤ ((j:ℝ)+1+1)*M := (div_le_iff₀ hm).mp (by
    rw [← Nat.cast_add_one,hj]
    exact (Nat.lt_floor_add_one _).le)
  refine ⟨↑j*M,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj',rfl⟩,
    ?_,?_⟩,?_,?_⟩
  all_goals
    simp only [← NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast]
    linarith only [h₁,h₂,ha,ha',hm,NNReal.coe_le_coe.mpr hL,hN]

/-- One exceptional event controls each deterministic cut in the bulk. -/
theorem uniform {p q : ℝ} (hM : 1 ≤ M) (hN : 2*(M:ℝ) ≤ N) (hL : L ≤ M)
    (hA : A ≤ beta M) (hD : 0 ≤ D) (hp : 0 ≤ p)
    (hs : ∀ i ∈ J.indices, J.site i ∈ window 0 R)
    (hc : ∀ b : ℝ≥0, L ≤ b → b+L ≤ N → process.real {ξ | ¬Narrow J b N A W ξ} ≤ p)
    (hg : ∀ S : Set ℝ, S.Countable → 0 ∈ S → (N:ℝ) ∈ S →
      law.real {y | ¬Global (Band.cuts S) N R D y} ≤ q) :
    ∃ F : Set Input, MeasurableSet F ∧ law.real F ≤ 2*((N:ℝ)/M)*p + q ∧
      ∀ a : ℝ≥0, 3*(M:ℝ) ≤ a → (a:ℝ) ≤ N/2 →
        ∀ᵐ y ∂law, y ∉ F → Narrow J a N A (W+4*D*spatialWidth M) (timeline y) := by
  obtain ⟨G,hG,hb,ha⟩ := mesh hM hN hL
  let B (b : ℝ≥0) := {y | ¬Narrow J b N A W (timeline y)}
  let I := {a : ℝ≥0 | 3*(M:ℝ) ≤ a ∧ (a:ℝ) ≤ N/2}
  let E (a : I) := {y | ¬Narrow J a.val N A (W+4*D*spatialWidth M) (timeline y)}
  have hm (i : I) : MeasurableSet (E i) :=
    (narrow_measurable J _ _ _ _).compl.preimage timeline_law.measurable
  have hB : law.real (⋃ b ∈ G, B b) ≤ 2*((N:ℝ)/M)*p := by
    have h (b : ℝ≥0) (hb' : b ∈ G) : law.real (B b) ≤ p :=
      (timeline_law.measureReal_preimage (s := {ξ | ¬Narrow J b N A W ξ})
        (narrow_measurable J _ _ _ _).compl.nullMeasurableSet).trans_le
          (hc b (hb b hb').1 (hb b hb').2)
    apply (measureReal_biUnion_finset_le _ _).trans
    apply (Finset.sum_le_sum h).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hG hp
  suffices hh : ∀ T : Set I, T.Countable →
      law.real (⋃ a ∈ T, E a) ≤ 2*((N:ℝ)/M)*p + q by
    obtain ⟨F,hF,hf,het⟩ := essential_union hm hh
    refine ⟨F,hF,hf,?_⟩
    intro a ha ha'
    filter_upwards [het ⟨a,ha,ha'⟩] with y hy hn using of_not_not (fun h => hn (hy h))
  intro T hT
  let S := insert (0:ℝ) (insert (N:ℝ)
    (((fun a : I => (a.val:ℝ)) '' T) ∪ ((fun b : ℝ≥0 => (b:ℝ)) '' (G : Set ℝ≥0))))
  have hS : S.Countable :=
    (((hT.image _).union (G.finite_toSet.countable.image _)).insert _).insert _
  have h₀ : (0:ℝ) ∈ S := Set.mem_insert _ _
  have ht : (N:ℝ) ∈ S := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add hB (hg S hS h₀ ht)))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [sampled hS] with y hy he
  obtain ⟨a,ha',he⟩ := Set.mem_iUnion₂.mp he
  obtain ⟨b,hb',hl,hu⟩ := ha a.val a.property.1 a.property.2
  have he₁ : (a.val:ℝ) ∈ S := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Or.inl (Set.mem_image_of_mem _ ha')))
  have he₂ : (b:ℝ) ∈ S := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Or.inr (Set.mem_image_of_mem _ hb')))
  have he₃ : a.val ≤ N := NNReal.coe_le_coe.mp
    (a.property.2.trans (half_le_self N.coe_nonneg))
  by_cases h : Global (Band.cuts S) N R D y
  · exact Or.inl (Set.mem_biUnion hb' (show y ∈ B b from fun h' =>
      he (narrow_move hy (Band.subset_cuts _ h₀) (Band.subset_cuts _ he₁)
        (Band.subset_cuts _ he₂) (Band.subset_cuts _ ht) he₃ hM hl hu hA hD h hs h')))
  · exact Or.inr h

end
end KPZ.Encounter
