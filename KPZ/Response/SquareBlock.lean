module

public import KPZ.Response.TaylorStep

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

def gridPoint (a : ℤ) (ℓ j : ℕ) := a + ((j*ℓ:ℕ):ℤ)

@[simp] theorem gridPoint_zero (a : ℤ) (ℓ : ℕ) : gridPoint a ℓ 0 = a := by
  simp [gridPoint]

theorem gridPoint_succ (a : ℤ) (ℓ j : ℕ) :
    gridPoint a ℓ (j+1) = gridPoint a ℓ j + ℓ := by
  simp only [gridPoint,Nat.succ_mul,Nat.cast_add,add_assoc]

theorem gridPoint_mono (a : ℤ) (ℓ : ℕ) : Monotone (gridPoint a ℓ) :=
  fun _ _ h => add_le_add_right (Int.ofNat_le.mpr (Nat.mul_le_mul_right _ h)) _

theorem gridPoint_mem {a : ℤ} {ℓ m R : ℕ} (ha : a ∈ window 0 R)
    (hb : a + ((m*ℓ:ℕ):ℤ) ∈ window 0 R) {j : ℕ} (hj : j ≤ m) :
    gridPoint a ℓ j ∈ window 0 R := by
  have h₁ := gridPoint_mono a ℓ (Nat.zero_le j)
  have h₂ := gridPoint_mono a ℓ hj
  rw [gridPoint_zero] at h₁
  change gridPoint a ℓ m ∈ window 0 R at hb
  rw [mem_window] at ha hb ⊢
  omega

/-- The sum of squared increments minus the Gaussian variances.  Dividing
by `m*ℓ` gives the average in (sq-block). -/
def blockSquares (V : ℝ≥0) (ℓ m : ℕ) (a : ℤ) (x : Heights) :=
  ∑ j ∈ Finset.range m, squareError V ℓ (gridPoint a ℓ j) (gridPoint a ℓ (j+1)) x

variable {P : Measure Heights} [IsProbabilityMeasure P] {V : ℝ≥0} {L : PriceList}
  {C B ε τ u : ℝ} {a : ℤ} {R m ℓ : ℕ}

private theorem quadratic_sum (L : PriceList) (hP : WalkBounds P C) (hτ : 0 < τ)
    (hb : NormBound P (blockSquares V ℓ m a) 2 (m*ℓ*B)) :
    |∑ j ∈ Finset.range m, L.quadraticTerm P V τ ℓ a a
      (gridPoint a ℓ j) (gridPoint a ℓ (j+1))| ≤ 1/τ * (m*ℓ*B) := by
  let F := fun j (p : Heights × Heights) => L.quadraticCoef τ a a p *
    squareError V ℓ (gridPoint a ℓ j) (gridPoint a ℓ (j+1)) p.1
  have hi (j : ℕ) : Integrable (F j) (P.prod (walkLaw V)) :=
    L.quadratic_integrable hP hτ V (gridPoint_succ a ℓ j) a a
  have hm := (L.quadratic_norm (Q := walkLaw V) hτ a a).mul (r := 1)
    (hb.comp measurePreserving_fst)
  have he : L.quadraticCoef τ a a * (blockSquares V ℓ m a ∘ Prod.fst) =
      fun p => ∑ j ∈ Finset.range m, F j p := by
    funext p
    simp only [Pi.mul_apply,Function.comp_apply,blockSquares,Finset.mul_sum,F]
  rw [he] at hm
  have hh := hm.mean le_rfl
  rw [integral_finsetSum _ (fun j _ => hi j)] at hh
  exact hh

theorem PriceList.Gap.block (h : L.Gap a (a+(m*ℓ:ℕ))) (hw : L.InWindow R)
    (hP : WalkBounds P C) (hQ : WalkBounds (walkLaw V) C)
    (hm : MixedAt P R ε) (hb : NormBound P (blockSquares V ℓ m a) 2 (m*ℓ*B))
    (hτ : 0 < τ) (hu : 0 < u) (hℓ : 0 < ℓ)
    (h₁ : a ∈ window 0 R) (h₂ : a+(m*ℓ:ℕ) ∈ window 0 R) :
    |L.value P V τ (a+(m*ℓ:ℕ)) - L.value P V τ a| ≤
      m * (stepError V C ε τ u ℓ (m*ℓ) + ℓ*B/(2*τ)) := by
  let z := gridPoint a ℓ
  let f := fun j => L.value P V τ (z j)
  let q := fun j => L.quadraticTerm P V τ ℓ a a (z j) (z (j+1))
  have hq : |∑ j ∈ Finset.range m, q j| ≤ 1/τ * (m*ℓ*B) := quadratic_sum L hP hτ hb
  have hs (j : ℕ) (hj : j ∈ Finset.range m) :
      |f (j+1) - f j - q j/2| ≤ stepError V C ε τ u ℓ (m*ℓ) := by
    have hj' := Finset.mem_range.mp hj
    have hn : a ≤ z j := by simpa [z] using gridPoint_mono a ℓ (Nat.zero_le j)
    have hb' : z (j+1) ≤ a+(m*ℓ:ℕ) := gridPoint_mono a ℓ hj'
    have he : z (j+1) = z j + ℓ := gridPoint_succ a ℓ j
    exact h.step_estimate hw hP hQ hm hτ hu (gridPoint_mem h₁ h₂ hj'.le)
      (gridPoint_mem h₁ h₂ hj') he hn hb' (by omega)
  have hh := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hs)
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub,← Finset.sum_div,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at hh
  change |f m - f 0 - _| ≤ _ at hh
  rw [show f 0 = L.value P V τ a by simp [f,z],show f m = L.value P V τ (a+(m*ℓ:ℕ))
    from rfl] at hh
  rw [mul_add,show (m:ℝ)*(ℓ*B/(2*τ)) = 1/τ * (m*ℓ*B) / 2 by ring]
  rw [abs_le] at hh hq ⊢
  constructor <;> linarith

end Response

end
end KPZ
