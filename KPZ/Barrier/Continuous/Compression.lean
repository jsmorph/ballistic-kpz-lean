module

public import KPZ.Barrier.Continuous.Confinement
public import KPZ.Compression.Likelihood

@[expose] public section

namespace KPZ.Barrier.RealTime

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Set Real
noncomputable section

variable {t τ : ℝ≥0} {n : ℕ} {S U : Set ℤ} {ω : Sample n}
  {D : Box} {x y : ℤ} {p : List ℕ} {r s R : ℝ}

def budget (R : ℝ) := 2*(R+20)+1

theorem region_bound (hR : 0 ≤ R) (hn : 1 ≤ n) (hτ : τ ≤ 1)
    (h : (n:ℝ) ≤ n*(τ:ℝ)+1) :
    Compression.cost (fun _ : Fin n => region R n) (fun _ => τ) (fun _ => 1) ≤ budget R := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hτ' : (τ:ℝ) ≤ 1 := by exact_mod_cast hτ
  have he : ((region R n).card:ℝ) ≤ budget R*n := by
    rw [region,budget]
    exact (card_band 0 (by positivity)).trans (by linarith)
  have hs : ((n:ℝ)*((τ:ℝ)-1))^2 ≤ 1 := by
    have h₀ : (n:ℝ)*((τ:ℝ)-1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hτ')
    have h₁ : -1 ≤ (n:ℝ)*((τ:ℝ)-1) := by linarith
    nlinarith
  rw [Compression.cost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    NNReal.coe_one,div_one]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    (Nat.cast_nonneg _)).trans ?_
  rw [show (n:ℝ)*(budget R*n*((τ:ℝ)-1)^2)=budget R*(n*((τ:ℝ)-1))^2 by ring]
  exact mul_le_of_le_one_right (by unfold budget; positivity) hs

theorem change_law (hR : 0 ≤ R) (hn : 1 ≤ n) (hτ : τ ≤ 1)
    (h : (n:ℝ) ≤ n*(τ:ℝ)+1) (S U : Set ℤ) (r : ℝ) :
    (grid τ n).real {ω | ¬Passage ω S U r} ^ 2 ≤
      exp (budget R) * (grid 1 n).real {ω | ¬Crossing (region R n) ω S U r} := by
  let D := fun _ : Fin n => region R n
  let F := {rs : Fin n → History | ¬ ∃ P, Trip (region R n) rs P ∧ P.site 0 ∈ S ∧
    P.site n ∈ U ∧ Low P 0 n r}
  have he (u : ℝ≥0) : (grid u n).real {ω | ¬Crossing (region R n) ω S U r} =
      (Compression.law D (fun _ => u)).real F :=
    (grid_boxes u D).measureReal_preimage (Set.to_countable F).measurableSet.nullMeasurableSet
  have hs : (grid τ n).real {ω | ¬Passage ω S U r} ≤
      (grid τ n).real {ω | ¬Crossing (region R n) ω S U r} := by
    exact measureReal_mono (fun ω hw hc => hw ⟨_,hc⟩) (measure_ne_top _ _)
  rw [he] at hs
  rw [he]
  refine (pow_le_pow_left₀ measureReal_nonneg hs _).trans ?_
  refine (Compression.comparison D (fun _ => τ)
    (t := fun _ => 1) (fun _ => zero_lt_one) F).trans ?_
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (region_bound hR hn hτ h)) measureReal_nonneg

theorem compression (hR : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ≥0, τ ≤ 1 → (n:ℝ) ≤ n*(τ:ℝ)+1 →
      ∀ B : Box, B ⊆ band 0 (R*n) → ∀ U : Set ℤ, ∀ r : ℝ,
        (grid τ n).real {ω | ¬Passage ω B U r} ^ 2 ≤
          exp (budget R) * ((grid 1 n).real {ω | ¬Passage ω B U r} + exp (-(n:ℝ)/2)) := by
  filter_upwards [restrict_passage hR,eventually_ge_atTop 1] with n he hn τ hτ h B hB U r
  exact (change_law hR hn hτ h B U r).trans
    (mul_le_mul_of_nonneg_left (he 1 le_rfl B hB U r) (exp_pos _).le)

end

end KPZ.Barrier.RealTime
