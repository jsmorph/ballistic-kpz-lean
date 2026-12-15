module

public import KPZ.Jump.Force.Event

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

namespace Force

variable {g₀ : ℝ}

theorem nearby_count (hM : 1 ≤ M) (hg : 0 < g₀) (v : ℝ) (δ : ℝ) :
    (↑((Finset.range (count M g₀)).filter fun i =>
      |v - center M g₀ i| < δ^2).card : ℝ) ≤ 2*δ^2/g₀+3 := by
  let S := (Finset.range (count M g₀)).filter fun i => |v-center M g₀ i| < δ^2
  change (S.card:ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with hs|hs
  · rw [hs,Finset.card_empty,Nat.cast_zero]
    positivity
  let i := S.min' hs
  let j := S.max' hs
  have hi : i ∈ S := S.min'_mem _
  have hj : j ∈ S := S.max'_mem _
  have hk (k) (hk : k ∈ S) : |v-location M g₀ k| ≤ δ^2 + g₀ := by
    obtain ⟨hk,he⟩ := Finset.mem_filter.mp hk
    exact (abs_sub_le _ _ _).trans
      (add_le_add he.le (center_close hM hg (Finset.mem_range.mp hk).le))
  have hsub : S ⊆ Finset.Icc i j :=
    fun k hm => Finset.mem_Icc.mpr ⟨S.min'_le k hm,S.le_max' k hm⟩
  have hij : i ≤ j := S.min'_le j hj
  have hS : (S.card:ℝ) ≤ (Finset.Icc i j).card := by exact_mod_cast Finset.card_le_card hsub
  rw [Nat.card_Icc,Nat.cast_sub (hij.trans (Nat.le_succ _)),Nat.cast_succ] at hS
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hk i hi)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hk j hj)
  unfold location at *
  apply hS.trans
  rw [← sub_le_iff_le_add,le_div_iff₀ hg]
  linarith only [h₂,h₃]

theorem forced_count (hM : 1 ≤ M) (hg : 0 < g₀) (hδ : 0 < δ) (τ : Time) (y : ℝ)
    (w : Pair) :
    (∑ i ∈ Finset.range (count M g₀),
      {p | Forced M δ (center M g₀ i) τ y p}.indicator (1 : Pair → ℝ) w) ≤
      2*δ^2/g₀+3 := by
  have hr : -M ≤ M := by linarith
  obtain ⟨⟨v,hv,he⟩,hi⟩ := achieved τ hr w y
  apply le_trans _ (nearby_count hM hg v δ)
  rw [← Finset.sum_boole]
  apply Finset.sum_le_sum
  intro i _
  by_cases hf : Forced M δ (center M g₀ i) τ y w
  · have hb := hi (mem_image_of_mem (offer τ w y) (center_mem hM g₀ i))
    rw [← he] at hb
    rw [indicator_of_mem (show w ∈ {p | Forced M δ (center M g₀ i) τ y p} from hf),
      ite_eq_left (hf.distance hδ hv hb)]
    exact le_rfl
  rw [indicator_of_notMem (show w ∉ {p | Forced M δ (center M g₀ i) τ y p} from hf)]
  split <;> norm_num

theorem probability_sum (σ : LineLaw) (ν : FieldLaw)
    (hM : 1 ≤ M) (hg : 0 < g₀) (hδ : 0 < δ) (τ : Time) (y : ℝ) :
    (∑ i ∈ Finset.range (count M g₀), probability σ ν M δ (center M g₀ i) τ y) ≤
      2*δ^2/g₀+3 := by
  let μ := (σ.prod ν : Measure Pair)
  let A (i : ℕ) := {p | Forced M δ (center M g₀ i) τ y p}
  have hm (i) : MeasurableSet (A i) := measurable_forced _ _ _ _ _
  have he (i) : probability σ ν M δ (center M g₀ i) τ y =
      ∫ w, (A i).indicator (1 : Pair → ℝ) w ∂μ := (integral_indicator_one (hm _)).symm
  have hi (i) := (indicator_test (hm i)).integrable μ
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  exact (integral_mono (integrable_finsetSum _ (fun i _ => hi i))
    (integrable_const (2*δ^2/g₀+3)) (forced_count hM hg hδ τ y)).trans_eq (by simp [μ])

theorem chance_sum (h : Brownian.Law σ 2) (ν : FieldLaw) :
    ∀ᶠ u : ℝ in atTop, ∀ M : ℝ, 1 ≤ M → M ≤ u → ∀ τ : Time, ∀ y : ℝ,
      (∑ i ∈ Finset.range (count M (gapSize u)),
        chance σ ν M (10*fluct u) (center M (gapSize u) i) τ y) ≤ u^4 := by
  filter_upwards [force_cost h ν 74,eventually_ge_atTop (8:ℝ)] with u hu hu' M hM hM' τ y
  have hp : 0 < u := by linarith
  have hb := fluct_pos hp
  have hg := gapSize_pos hp
  refine (Finset.sum_le_sum (fun i _ => hu M (fluct u) (center M (gapSize u) i) hb τ y)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hi := probability_sum σ ν hM hg hb τ y
  have hj : 2*fluct u^2/gapSize u = 2*u^2 := by rw [fluct,gapSize_eq];field_simp
  rw [hj] at hi
  have hk := count_gap hu' hM hM'
  have h₀ : (count M (gapSize u):ℝ)*(1/u^74) ≤ 1 := by
    rw [mul_one_div,div_le_iff₀ (by positivity),one_mul]
    exact hk
  refine (add_le_add (mul_le_mul_of_nonneg_left hi hp.le) h₀).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hu' (show 0 ≤ u^3 by positivity),
    le_self_pow₀ (show 1 ≤ u by linarith) (show 3 ≠ 0 by decide)]

end Force

end
end KPZ.Jump
