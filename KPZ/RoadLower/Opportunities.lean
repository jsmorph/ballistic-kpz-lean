module

public import KPZ.RoadLower.Bounded

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α a b c p q s t u : ℝ} {i j k m n r N R Λ : ℕ}
  {x y z w : ℤ} {D : Box}

open Penalty Road Barrier

variable {h l : ℤ} {Z : Environment} {X : ℤ → ℤ} {B : Block n}

variable {θ C : ℝ} {d e l₀ : ℤ}
open scoped Classical

open ProbabilityTheory
variable {ω η : Inputs}

variable {S U : Finset Point} {A B' : Set Inputs}

variable {Y : ℤ → ℤ}


variable {K L M : ℝ}

structure Fine (i Λ : ℕ) : Prop where
  mesh : Dyad.duration i ^ 4 ≤ Λ
  nonneg : 0 ≤ Penalty.v Λ
  error : |speed-Penalty.v Λ| * 2^i ≤ 1

theorem Fine.pos (h : Fine i Λ) : 0 < Λ :=
  lt_of_lt_of_le (pow_pos (Dyad.duration_pos i) _) h.mesh

theorem Fine.mono (h : Fine j Λ) (hi : i ≤ j) : Fine i Λ := by
  have ht : Dyad.duration i ≤ Dyad.duration j := Nat.pow_le_pow_right (by decide) hi
  exact ⟨(Nat.pow_le_pow_left ht _).trans h.mesh,h.nonneg,
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi)
      (abs_nonneg _)).trans h.error⟩

theorem lattice_weights (A : Setup α) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i : ℕ in atTop, ∀ Λ, Fine i Λ →
      ∀ D : Box, ∀ S U : Set ℤ, Short S (Dyad.radius α i) ∨ Short U (Dyad.radius α i) →
        expectedWeight Λ (Dyad.duration i*Λ^10) D (1/amplitude α i) S U ≤ factor C := by
  obtain ⟨C,hC,h⟩ := A.free_bound Nat.one_pos zero_lt_one
  refine ⟨3+C,by linarith,?_⟩
  filter_upwards [h,(amplitude_large A.alpha).eventually_ge_atTop speed] with
    i hi hv Λ hΛ D S U hSU
  have ha := amplitude_pos α i
  have hz : 1/amplitude α i * speed ≤ 1 := by
    rwa [div_mul_eq_mul_div,div_le_iff₀ ha,one_mul,one_mul]
  have he : 1/amplitude α i * |speed-Penalty.v Λ| * Dyad.duration i ≤ 1 := by
    rw [mul_assoc,cast_duration]
    exact (mul_le_of_le_one_right (by positivity) hΛ.error).trans
      ((div_le_one ha).mpr (amplitude_one _ _))
  rw [factor_add]
  exact (weight_bound hΛ.pos (by positivity) hz he _ _ _).trans
    (mul_le_mul_right (hi _ (by simp) _ _ _ hSU) _)

theorem bounded (A : Setup α) (hp : 0 < p) (hK : 0 < K) :
    ∃ L M : ℝ, 1 ≤ L ∧ 1 ≤ M ∧ ∀ᶠ i : ℕ in atTop, ∀ Λ, Fine i Λ →
      ∀ R : ℕ, L*Dyad.radius α i ≤ R → ∀ y : ℤ, |(y:ℝ)| ≤ Dyad.radius α i →
      ∀ a : ℝ, a ≤ K*amplitude α i →
      p ≤ (clocks (Dyad.duration i)).real (offer (Dyad.duration i) 0 y a) →
      p/4 ≤ (inputs Λ).real (BoundedLeg Λ (KPZ.window 0 R) 0 (Dyad.duration i*Λ^10) 0 y
        (a+1) (M*amplitude α i)) := by
  obtain ⟨L,hL,hw⟩ := wall A hp hK
  obtain ⟨C,hC,hc⟩ := lattice_weights A
  let M := C+|log (p/16)|
  have hM : exp (C-M) ≤ p/16 := by
    apply le_trans _ (exp_log (by positivity : 0 < p/16)).le
    apply exp_le_exp.mpr
    unfold M
    linarith only [neg_le_abs (log (p/16))]
  have hM' : 0 ≤ M := by unfold M; linarith [abs_nonneg (log (p/16))]
  have ht : Tendsto Dyad.duration atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)
  have ht' : Tendsto (fun i => (Dyad.duration i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  refine ⟨L+2,K+1+2*M,by linarith,by linarith,?_⟩
  filter_upwards [hw,hc,ht.eventually (small_errors hp K),
    (radius_large A.alpha A.half).eventually_ge_atTop 1,
    (price_limit A.half).eventually (gt_mem_nhds zero_lt_one),
    ht'.eventually_ge_atTop (L+1)] with i hw hc hi hr ht hi' Λ hΛ R hR y hy a ha ho
  let r := ⌈L*Dyad.radius α i⌉₊
  have hr₁ : L*Dyad.radius α i ≤ r := Nat.le_ceil _
  have hr₂ : (r:ℝ) < L*Dyad.radius α i+1 := Nat.ceil_lt_add_one (by
    exact mul_nonneg (zero_le_one.trans hL) (zero_le_one.trans hr))
  have hr₃ : r+1 ≤ R := by
    have h : (r:ℝ)+1 ≤ R := by linarith only [hr₂,hR,hr]
    exact_mod_cast h
  have hu : Dyad.radius α i ≤ Dyad.duration i := by
    rw [cast_duration,Dyad.radius]
    exact mul_le_of_le_one_right (by positivity) (angle_one _ _)
  have hr₄ : r ≤ Dyad.duration i ^ 2 := by
    have h : (r:ℝ) ≤ (Dyad.duration i:ℝ)^2 := by
      linarith only [hr₂,hr,hu,mul_le_mul_of_nonneg_left hu (zero_le_one.trans hL),
        mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α := ℝ) (Dyad.duration i))]
    exact_mod_cast h
  obtain ⟨h₁,h₂,h₃⟩ := hi Λ r hΛ.mesh hr₄
  have hb : amplitude α i ≤ Dyad.duration i := by
    rw [cast_duration]
    exact (div_le_one (by positivity : (0:ℝ)<2^i)).mp (show price α i < 1 from ht).le
  have hy₁ : y.natAbs ≤ Dyad.duration i := by
    exact (Nat.cast_le (α := ℝ)).mp (by simpa using hy.trans hu)
  have hy₂ : y.natAbs ≤ r+1 := by
    have h : |(y:ℝ)| ≤ r := hy.trans ((le_mul_of_one_le_left (Dyad.radius_pos _ _).le hL).trans hr₁)
    exact Nat.le_succ_of_le ((Nat.cast_le (α := ℝ)).mp (by simpa using h))
  have h₄ := lattice_leg hΛ.pos hΛ.nonneg (by simpa using hΛ.error :
    |speed-Penalty.v Λ| * (Dyad.duration i:ℝ) ≤ 1) hy₁ hy₂
    (show a+1 ≤ (Λ:ℝ)/2 by linarith only [h₁,ha,mul_le_mul_of_nonneg_left hb hK.le])
    (amplitude_pos α i) h₂ h₃ (hc _ hΛ _ _ _ (.inl (short_singleton (Dyad.radius_pos _ _).le _)))
    (hc _ hΛ _ _ _ (.inr (short_singleton (Dyad.radius_pos _ _).le _))) hM (hw _ hr₁ y a ha ho)
  refine h₄.trans (measureReal_mono (leg_mono ?_ le_rfl ?_) (measure_ne_top _ _))
  · exact fun x hx => mem_window.mpr ((mem_window.mp hx).trans hr₃)
  linarith only [ha,amplitude_one α i]

end
end KPZ.RoadLower
