module

public import KPZ.Spatial.Basic
public import KPZ.Drift.ZoomEvents

@[expose] public section

namespace KPZ.Spatial

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open Drift Intrinsic
variable {σ : LineLaw} {ν : FieldLaw} {τ : Time} {ι : Type} [Fintype ι]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {r K C M a b : ℝ}

theorem cover (hr : 0 < r) (hK : 1 ≤ K) (hM : 1 ≤ M) (hab : a ≤ b)
    (hb : b ≤ a + M*r) (hC : 0 ≤ C) {P : ℝ → Ω → Prop}
    (h : ∀ z ∈ Icc a b, Except μ C (P z)) :
    Except μ (K*C*(M+1)) (fun ω => ∀ y ∈ Icc a b,
      ∃ z ∈ Icc a b, |y-z| ≤ r/K ∧ P z ω) := by
  have hk := zero_lt_one.trans_le hK
  have hm := zero_lt_one.trans_le hM
  have ht := div_pos hr hk
  let z (i : ℕ) := min b (a + i*(r/K))
  let S := Finset.range (⌊M*K⌋₊+1)
  have hz (i : ℕ) : z i ∈ Icc a b :=
    ⟨le_min hab (le_add_of_nonneg_right (by positivity)),min_le_left _ _⟩
  have hs : (S.card:ℝ) ≤ K*(M+1) := by
    rw [show S.card = ⌊M*K⌋₊+1 from Finset.card_range _,Nat.cast_add_one]
    linarith only [hK,Nat.floor_le (show 0 ≤ M*K by positivity)]
  have hs' := (mul_le_mul_of_nonneg_right hs hC).trans_eq
    (show K*(M+1)*C = K*C*(M+1) by ring)
  apply ((all_except (S := S) (P := fun i => P (z i))
    (fun i _ => h _ (hz i))).mono hs').imp
  intro ω hω y hy
  let u := (y-a)/(r/K)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hy.1) ht.le
  have hu' : u ≤ M*K := (div_le_iff₀ ht).mpr (by
    rw [mul_assoc,mul_div_cancel₀ _ hk.ne']; linarith only [hy.2,hb])
  let i := ⌊u⌋₊
  have hi : i ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hu'))
  refine ⟨z i,hz i,?_,hω _ hi⟩
  have hl := (le_div_iff₀ ht).mp (Nat.floor_le hu)
  have h₁ := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one u)
  change (i:ℝ)*(r/K) ≤ y-a at hl
  have h₂ : a+i*(r/K) ≤ y := by linarith only [hl]
  rw [show z i = a + i*(r/K) from min_eq_right (h₂.trans hy.2),abs_of_nonneg (sub_nonneg.mpr h₂)]
  unfold i
  linarith only [h₁]

theorem simultaneous {P : ι → Ω → Prop} (h : ∀ i, Except μ C (P i)) :
    Except μ (Fintype.card ι*C) (fun ω => ∀ i, P i ω) := by
  simpa only [Finset.card_univ,Finset.mem_univ,forall_const] using
    all_except (P := P) (S := Finset.univ) (fun i _ => h i)

end
end KPZ.Spatial
