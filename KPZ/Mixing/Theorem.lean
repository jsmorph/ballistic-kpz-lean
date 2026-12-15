module

public import KPZ.Mixing.Parameters

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Interpolation Equilibrium Response Real

abbrev Window := C(Set.Icc (0:ℝ) 1,ℝ)

def index (m : ℕ) (i : ℤ) : Fin (m+1) := ⟨min i.toNat m, Nat.lt_succ_of_le (min_le_right _ _)⟩

def interpolate (m : ℕ) (g : Nodes m) : Window where
  toFun t := line (m*t.val) (g ∘ index m)
  continuous_toFun := continuous_line (f := fun i _ => g (index m i))
    (by fun_prop) fun _ => continuous_const

theorem interpolate_grid {m : ℕ} (g : Nodes m) (i : Fin (m+1))
    (t : Set.Icc (0:ℝ) 1) (ht : m*t.val = (i.val:ℝ)) :
    interpolate m g t = g i := by
  change line _ _ = _
  rw [ht,← Int.cast_natCast,line_int,Function.comp_apply]
  congr 1
  exact Fin.ext (by simp [index,Nat.le_of_lt_succ i.isLt])

theorem interpolate_lipschitz (m : ℕ) : LipschitzWith 1 (interpolate m) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [NNReal.coe_one,one_mul]
  apply (ContinuousMap.dist_le dist_nonneg).mpr
  intro t
  rw [Real.dist_eq]
  have h (i : ℤ) : |f (index m i) - g (index m i)| ≤ dist f g := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist _ _ _
  apply le_trans _ (Intrinsic.line_bound (x := m*t.val)
    (f := fun i => f (index m i) - g (index m i)) (fun i _ => h i))
  apply le_of_eq
  congr 1
  simp only [interpolate,ContinuousMap.coe_mk,line,Function.comp_apply,smul_eq_mul]
  ring

def observe (ρ : ProbabilityMeasure Profile) (m : ℕ) (a : ℤ) (w : Profile) : Window :=
  interpolate m (nodes m a (Profiles.c ρ m) (fun j => Profiles.value j w))

theorem observe_grid (ρ : ProbabilityMeasure Profile) (m : ℕ) (a : ℤ) (w : Profile)
    (i : Fin (m+1)) (t : Set.Icc (0:ℝ) 1) (ht : m*t.val = (i.val:ℝ)) :
    observe ρ m a w t = ((pin w (a+i.val):ℝ)-pin w a)/Profiles.c ρ m :=
  interpolate_grid _ i t ht

/-- The estimate (intrinsic-mix-rate).  Separation of left endpoints suffices.
The constant grows at most linearly in the number of intervals. -/
theorem spatial_mixing {ρ : ProbabilityMeasure Profile} (hρ : StationarySlopes ρ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {ι : Type} [Fintype ι], ∀ M D : ℝ, 1 ≤ M → M ≤ D →
      ∀ (m : ι → ℕ), (∀ i, 0 < m i ∧ (m i:ℝ) ≤ M) →
      ∀ (a : ι → ℤ), Pairwise (fun i j => D ≤ |(a i:ℝ) - a j|) →
      ∀ F : ι → Window → ℝ, (∀ i f, |F i f| ≤ 1) → (∀ i, LipschitzWith 1 (F i)) →
        |(∫ w, ∏ i, F i (observe ρ (m i) (a i) w) ∂(ρ : Measure Profile)) -
          ∏ i, ∫ w, F i (observe ρ (m i) (a i) w) ∂(ρ : Measure Profile)| ≤
          C * Fintype.card ι * (M/D)^(2*η) := by
  obtain ⟨C,η,hC,hη,h⟩ := mixing hρ
  refine ⟨C,η,hC,hη,?_⟩
  intro ι _ M D hM hD m hm a ha F hF hl
  let G (i : ι) : Test (m i) :=
    ⟨F i ∘ interpolate (m i),fun _ => hF i _,by simpa using (hl i).comp (interpolate_lipschitz (m i))⟩
  exact h M D hM hD m hm a ha G

end
end KPZ.Mixing
