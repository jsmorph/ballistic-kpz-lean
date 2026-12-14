module

public import KPZ.Response.MeshPrices
public import KPZ.Response.TailMoments

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {P : Measure Heights} [IsProbabilityMeasure P]
    {r : ℕ} {I : Finset ℤ} {C : ℝ}

@[fun_prop] theorem measurable_pricedMax {Ω : Type*} [MeasurableSpace Ω]
    {F : ℤ → Ω → ℝ} (hF : ∀ i, Measurable (F i)) (hI : I.Nonempty) (f : ℤ → ℝ) :
    Measurable (pricedMax F I hI f) := by
  have h := Finset.measurable_sup' hI (f := fun i x => F i x + f i)
    (fun i _ => (hF i).add measurable_const)
  convert h using 1
  funext x
  simp only [pricedMax,Finset.sup'_apply]

def RoundingBound (P : Measure Heights) (r : ℕ) (C : ℝ) : Prop :=
  ∀ (I : Finset ℤ) (hI : I.Nonempty) (z : ℤ → ℤ) (f : ℤ → ℝ)
    (k : ℝ) (D : ℕ), 0 < k → 0 < D → (I.card:ℝ) ≤ k^r →
    (∀ i ∈ I, (z i-i).natAbs ≤ D) →
    |(∫ x, pricedMax walk I hI f x ∂P) - ∫ x, pricedMax (walk ∘ z) I hI f x ∂P| ≤
      C*k*√(D:ℝ)

theorem Diffusive.rounding (h : Diffusive P)
    (ht : ∀ i, MeasurePreserving (translate i) P P) (hr : 3 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ RoundingBound P r C := by
  obtain ⟨A,hA,h'⟩ := h.increment_moments ht (show 0 < r by omega)
  have hi (i : ℤ) : Integrable (walk i) P := by
    obtain ⟨_,_,hf⟩ := h 1 (by decide)
    exact (hf i).finite.integrable (by norm_num)
  let C := 1 + 2^1*A^r*shellSum
  have hC : 0 < C := by have := shellSum_pos; unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro I hI z f k D hk hD hc hz
  let X := pricedMax walk I hI f - pricedMax (walk ∘ z) I hI f
  have hm : Measurable X := (measurable_pricedMax measurable_walk hI f).sub
    (measurable_pricedMax (F := walk ∘ z) (fun _ => measurable_walk _) hI f)
  have hb : NormBound P X 1 (C*(k*√(D:ℝ))) := by
    have hh : NormBound P X 1
        ((1+2^1*A^r*shellSum)^(ENNReal.toReal 1)⁻¹ * (k*√(D:ℝ))) := by
      apply norm_of_tail (r := 1) le_rfl (by norm_num) (by decide : 0 < 1)
        (by norm_num) (by positivity) (by positivity) hm
      intro u hu
      have hu' := zero_lt_one.trans_le hu
      let E := fun i => {x | u*k*√(D:ℝ) < |increment i (z i) x|}
      have hs : {x | u^(1:ℝ)*(k*√(D:ℝ)) < |X x|} ⊆ ⋃ i ∈ I, E i := by
        intro x hx
        by_contra he
        change u^(1:ℝ)*(k*√(D:ℝ)) < |X x| at hx
        refine (not_lt_of_ge ?_) hx
        rw [rpow_one,← mul_assoc]
        simp only [X,pricedMax,Pi.sub_apply]
        apply max_difference hI
        intro i hi
        have h₁ := show x ∉ E i from fun h₂ =>
          he (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,h₂⟩⟩)
        rw [add_sub_add_right_eq_sub,abs_sub_comm]
        exact le_of_not_gt h₁
      apply (measureReal_mono hs (measure_ne_top _ _)).trans
      apply (measureReal_biUnion_finset_le I E).trans
      apply (I.sum_le_card_nsmul _ (A^r/(u*k)^r)
        (fun i hi => (h' _ _ _ (hz _ hi)).tail (by omega) (by positivity) (by positivity))).trans
      rw [nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
      rw [mul_pow,mul_div_assoc',mul_comm (k^r),mul_div_mul_right _ _ (by positivity : k^r ≠ 0)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hu hr)
    simpa only [ENNReal.toReal_one,inv_one,rpow_one] using hh
  have he := integral_sub' (pricedMax_integrable hi hI f)
    (pricedMax_integrable (F := walk ∘ z) (fun _ => hi _) hI f)
  rw [← he,mul_assoc]
  exact hb.mean le_rfl

theorem grid_round {T J D : ℕ} (hD : 0 < D) (hT : T ≤ J*D)
    (hI : I.Nonempty) (hi : I ⊆ window 0 T) (f : ℤ → ℝ) :
    ∃ z : ℤ → ℤ, (PriceList.mk I hI z f).OnGrid (-(J*D:ℕ):ℤ) D (2*J) ∧
      ∀ i ∈ I, (z i - i).natAbs ≤ D := by
  let a : ℤ := -((J*D:ℕ):ℤ)
  let j := fun i : ℤ => (i-a).toNat / D
  have hs (i : ℤ) (h : i ∈ I) : a ≤ i ∧ (i-a).toNat ≤ 2*J*D := by
    have hm := mem_window.mp (hi h)
    rw [mul_assoc]
    unfold a
    omega
  refine ⟨fun i => gridPoint a D (j i),?_,?_⟩
  · intro i h
    refine ⟨j i,?_,rfl⟩
    exact (Nat.div_le_div_right (hs i h).2).trans (Nat.mul_div_cancel _ hD).le
  intro i h
  have hu : j i * D ≤ (i-a).toNat := Nat.div_mul_le_self _ _
  have hl : (i-a).toNat < j i * D + D := by
    simpa only [j,Nat.succ_mul,mul_comm D] using Nat.lt_mul_div_succ (i-a).toNat hD
  have hh := (hs i h).1
  dsimp only [gridPoint]
  omega

open PriceList

theorem compare_on_grid {V : ℝ≥0} {T J R m ℓ : ℕ} {A B ε τ u k : ℝ}
    (hP : WalkBounds P C) (hQ : WalkBounds (walkLaw V) C)
    (hp : RoundingBound P r A) (hq : RoundingBound (walkLaw V) r A)
    (hm : MixedAt P R ε) (hb : ∀ j : ℤ, NormBound P (blockSquares V ℓ m j) 2 (m*ℓ*B))
    (hτ : 0 < τ) (hu : 0 < u) (hℓ : 0 < ℓ) (hm' : 0 < m)
    (hk : 0 < k) (hT : T ≤ J*(m*ℓ)) (hR : J*(m*ℓ) ≤ R)
    (hi : I ⊆ window 0 T) (hI : I.Nonempty) (hc : (I.card : ℝ) ≤ k^r) (f : ℤ → ℝ) :
    |(∫ x, pricedMax walk I hI f x ∂P) - ∫ x, pricedMax walk I hI f x ∂walkLaw V| ≤
      2*(A*k*√((m*ℓ:ℕ):ℝ) + τ*log I.card) +
      2*J * (m * (stepError V C ε τ u ℓ (m*ℓ) + ℓ*B/(2*τ))) := by
  have hd := Nat.mul_pos hm' hℓ
  obtain ⟨z,hz,hz'⟩ := grid_round hd hT hI hi f
  have h₁ := hp I hI z f k _ hk hd hc hz'
  have h₂ := hq I hI z f k _ hk hd hc hz'
  have h₃ := integral_smoothPrice_bound hP.integrable hτ hI z f
  have h₄ := integral_smoothPrice_bound hQ.integrable hτ hI z f
  have ha : (-((J*(m*ℓ):ℕ):ℤ)) ∈ window 0 R := by rw [mem_window]; omega
  have he : gridPoint (-((J*(m*ℓ):ℕ):ℤ)) (m*ℓ) (2*J) ∈ window 0 R := by
    rw [gridPoint,mul_assoc 2,mem_window]
    omega
  have hh := hz.compare hP hQ hm hb hτ hu hℓ ha he
  simp only [Nat.cast_mul,Nat.cast_ofNat,abs_le] at hh h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith

end Response

end
end KPZ
