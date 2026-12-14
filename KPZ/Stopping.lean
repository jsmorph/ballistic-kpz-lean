module

public import KPZ.Continuation

@[expose] public section

namespace KPZ

open MeasureTheory Filter
open scoped NNReal
noncomputable section

theorem deficit_record (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (D : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ H : ℕ, D ≤ H ∧ ∀ k ≤ D, f (H-k) ≤ f H + δ := by
  let c : ℝ := δ / (D+1)
  have hc : 0 < c := by unfold c; positivity
  let g := fun i : ℕ => f i + c*i
  obtain ⟨d,_,hm⟩ := (Finset.range (D+1)).exists_max_image g (by simp)
  obtain ⟨n,hn⟩ := exists_nat_gt (g d/c)
  have hh : g d < g n :=
    ((div_lt_iff₀ hc).mp hn).trans_le (by unfold g; linarith [hf n])
  obtain ⟨H,hmem,hH⟩ := (Finset.range (n+1)).exists_max_image g (by simp)
  have he : D ≤ H := by
    by_contra! h
    exact hh.not_ge ((hH n (by simp)).trans (hm H (Finset.mem_range.mpr (by omega))))
  refine ⟨H,he,fun k hk => ?_⟩
  have ha := hH (H-k) (by
    apply Finset.mem_range.mpr
    have := Finset.mem_range.mp hmem
    omega)
  have hb : c*k ≤ δ := by
    calc
      _ ≤ c*((D:ℝ)+1) := mul_le_mul_of_nonneg_left (by exact_mod_cast (show k ≤ D+1 by omega)) hc.le
      _ = δ := div_mul_cancel₀ _ (by positivity)
  unfold g at ha
  rw [Nat.cast_sub (hk.trans he)] at ha
  linarith

variable {H m n k D : ℕ} {p δ e : ℝ} {τ : ℝ≥0}

def RegularHorizon (p : ℝ) (τ : ℝ≥0) (H D : ℕ) (δ : ℝ) : Prop :=
  D ≤ H ∧ ∀ k ≤ D,
    tiltMean p (H*τ) ≤ tiltMean p ((H-k : ℕ)*τ) + tiltSpeed p * (k*(τ:ℝ)) + δ

theorem regular_horizon (p : ℝ) (τ : ℝ≥0) (D : ℕ) (hd : 0 < δ) :
    ∃ H, RegularHorizon p τ H D δ := by
  let f := fun n : ℕ => tiltSpeed p * (n*(τ:ℝ)) - tiltMean p (n*τ)
  have hf (n : ℕ) : 0 ≤ f n := by
    apply sub_nonneg.mpr
    simpa using tiltMean_le p (n*τ)
  obtain ⟨H,hH,h⟩ := deficit_record f hf D hd
  refine ⟨H,hH,fun k hk => ?_⟩
  have he := h k hk
  unfold f at he
  rw [Nat.cast_sub (hk.trans hH)] at he
  linarith

def surplus (p : ℝ) (τ : ℝ≥0) (δ : ℝ) (ω : Fin H → Slice) :=
  gridMax p ω - (tiltMean p (H*τ) + δ)

theorem surplus_integrable (p : ℝ) (τ : ℝ≥0) (δ : ℝ) (H : ℕ) :
    Integrable (surplus p τ δ) (grid τ H) :=
  (gridMax_integrable _ _ _).sub (integrable_const _)

theorem surplus_mean (p : ℝ) (τ : ℝ≥0) (δ : ℝ) (H : ℕ) :
    ∫ ω, surplus p τ δ ω ∂grid τ H = -δ := by
  unfold surplus
  rw [integral_sub (gridMax_integrable _ _ _) (integrable_const _),gridMax_mean,integral_const,
    probReal_univ,one_smul]
  ring

theorem grid_prefix_le {A : Set (Fin H → Slice)} (hk : k ≤ H) (hA : Known k A) :
    ∫ ω in A, gridMax p (part 0 k ω) + tiltMean p ((H-k : ℕ)*τ) ∂grid τ H ≤
      ∫ ω in A, gridMax p ω ∂grid τ H := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  exact grid_prefix_integral p τ hA

theorem RegularHorizon.prefix (h : RegularHorizon p τ H D δ)
    {A : Set (Fin H → Slice)} (hk : k ≤ D) (hA : Known k A) :
    ∫ ω in A, gridMax p (part 0 k ω) - (tiltSpeed p * (k*(τ:ℝ)) + 2*δ) ∂grid τ H ≤
      ∫ ω in A, surplus p τ δ ω ∂grid τ H := by
  have hK : k ≤ H := hk.trans h.1
  have hi : Integrable (fun ω => gridMax p (part 0 k ω)) (grid τ H) :=
    (part_grid τ (show 0+k ≤ H by omega)).integrable_comp_of_integrable (gridMax_integrable p τ k)
  have hp := grid_prefix_le (p := p) (τ := τ) hK hA
  rw [integral_add hi.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul] at hp
  unfold surplus
  rw [integral_sub hi.integrableOn (integrable_const _),
    integral_sub (gridMax_integrable _ _ _).integrableOn (integrable_const _),
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (h.2 k hk) (measureReal_nonneg (μ := grid τ H) (s := A))]

end
end KPZ
