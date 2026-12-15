module

public import KPZ.Brownian.List

@[expose] public section

namespace KPZ.Brownian

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability Equilibrium
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ} {A W : Curve} {σ : LineLaw}
    {ν : FieldLaw} {ι : Type} [Fintype ι] [Nonempty ι] {a b : ℝ}

open Response Calibration

private theorem normalize {c : ℝ} (hc : 0 < c) (j : ℤ) (s : ℝ)
    (v : ι → ℝ) (z : ι → ℤ) (y : Heights) :
    (best (fun i : Option ι => i.elim j z) (fun i => i.elim (c*s) (fun i => -c*v i)) y
      - walk j y) / c =
    max s (highest v (fun i => walk (z i) y / c - walk j y / c)) := by
  rw [option_best, ← max_sub_sub_right, ← max_div_div_right hc.le]
  simp only [Option.elim_none, Function.comp_def, Option.elim_some, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hc.ne']
  unfold best highest
  rw [sub_eq_add_neg, Finset.sup'_add, Finset.sup'_div₀ hc.le]
  congr 2
  funext i
  field_simp
  ring

private theorem grid (hn : 0 < n) (w : Profile) (x : ℝ) :
    scaled n w (Profiles.point n x) = walk (position n x) (realSlopes w) / beta n := by
  rw [Profiles.point, scaled_grid hn, walk_realSlopes]
  rfl

theorem discrete_bound {R : ℕ} {ε : ℝ} {n : ℕ} (hn : 0 < n)
    (hm : MixedAt (stationaryLaw ρ) R ε)
    (ha : position n a ∈ window 0 R) (hb : position n b ∈ window 0 R)
    (hab : a ≤ b) (s : ℝ) (v x : ι → ℝ) (hx : ∀ i, x i ≤ a)
    (hz : ∀ i, position n (x i) ∈ window 0 R) :
    |∫ w, discrete s v x a b n w ∂(ρ : Measure Profile)| ≤ ε / beta n ^ 2 := by
  let z := fun i : Option ι => i.elim (position n a) (position n ∘ x)
  let p := fun i : Option ι => i.elim (beta n*s) (fun i => -beta n*v i)
  have hpos : Monotone (position n) := fun _ _ h => Int.floor_mono
    (mul_le_mul_of_nonneg_left h (spatialWidth_pos (Nat.cast_pos.mpr hn)).le)
  have hi (i) : z i ∈ window 0 R ∧ z i ≤ position n a := by
    cases i with
    | none => exact ⟨ha,le_rfl⟩
    | some i => exact ⟨hz i,hpos (hx i)⟩
  have hu := list_bound hm ha hb (hpos hab) z p hi
  have he (w) : discrete s v x a b n w =
      (best z p (realSlopes w) - walk (position n a) (realSlopes w)) *
      (walk (position n b) (realSlopes w) - walk (position n a) (realSlopes w)) /
      (beta n ^ 2) := by
    rw [sq, ← div_mul_div_comm]
    unfold discrete product earlier z p
    rw [normalize (beta_pos n) _ s v]
    simp only [Function.comp_apply,grid hn,sub_div]
  simp_rw [he]
  rw [integral_div, abs_div, abs_of_nonneg (sq_nonneg (beta n))]
  exact div_le_div_of_nonneg_right hu (sq_nonneg _)

end
end KPZ.Brownian
