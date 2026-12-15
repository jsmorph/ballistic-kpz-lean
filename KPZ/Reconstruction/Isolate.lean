module

public import KPZ.Reconstruction.Peaks

@[expose] public section

namespace KPZ.Reconstruction

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {P Q : FieldLaw} {τ : Time} {m : ℕ}

def heights (S : Finset ℝ) (n : ℕ) (z : S) := -(n:ℝ) * (z:ℝ)^2
def tilts (x : Fin m → ℝ) (n : ℕ) (i : Fin m) := 2*(n:ℝ)*x i
def points (τ : Time) (x y : Fin m → ℝ) (F : Passage) :=
  fun i => fieldAt F 0 τ.val τ.property (x i) (y i)

@[fun_prop] theorem measurable_points (τ : Time) (x y : Fin m → ℝ) :
    Measurable (points τ x y) := by
  unfold points fieldAt
  exact Measurable.of_eval fun _ => ContinuousMap.measurable_eval _

theorem select (τ : Time) (F : Passage) (x y : Fin m → ℝ) (S : Finset ℝ)
    [Nonempty S] (hx : ∀ i, x i ∈ S) :
    Tendsto (fun n i => values τ (tilts x n) y Subtype.val (heights S n) F i - (n:ℝ)*(x i)^2)
      atTop (𝓝 (points τ x y F)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have he (z : S) (n : ℕ) :
      heights S n z + offer τ (linearDrift (tilts x n i),F) (y i) z =
        fieldAt F 0 τ.val τ.property z (y i) + n*(x i)^2 - n*((z:ℝ)-x i)^2 := by
    simp only [heights,offer,tilts,linearDrift_apply]
    ring
  have hm : ∀ᶠ n : ℕ in atTop, ∀ z : S,
      fieldAt F 0 τ.val τ.property z (y i) - points τ x y F i ≤ n*((z:ℝ)-x i)^2 := by
    refine eventually_all.mpr fun z => ?_
    by_cases h : (z:ℝ) = x i
    · simp [h,points]
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      (sq_pos_of_ne_zero (sub_ne_zero.mpr h))).eventually_ge_atTop _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hm] with n hn
  symm
  rw [sub_eq_iff_eq_add,values,Flat.Tents.optimum]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun z _ => ?_
    rw [he]
    linarith only [hn z]
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (⟨x i,hx i⟩ : S)))
  rw [he]
  simp [points]

theorem Agreement.points (ha : Agreement σ P Q) (hp : Normalized σ P) (hq : Normalized σ Q)
    (hs : Flat.Growth σ) (τ : Time) (x y : Fin m → ℝ) :
    IdentDistrib (points τ x y) (points τ x y) (P : Measure Passage) (Q : Measure Passage) := by
  classical
  let S := insert (0:ℝ) (Finset.univ.image x)
  let : Nonempty S := ⟨⟨0,Finset.mem_insert_self _ _⟩⟩
  have hx : ∀ i, x i ∈ S := fun i => Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem x (Finset.mem_univ i))
  have he (n : ℕ) := ha.peaks hp hq hs τ (tilts x n) y Subtype.val_injective (heights S n)
  exact identify (fun n => (he n).comp (u := fun v i => v i - (n:ℝ)*(x i)^2) (by fun_prop))
    (measurable_points τ x y) (ae_of_all _ fun F => select τ F x y S hx)
    (ae_of_all _ fun F => select τ F x y S hx)

end
end KPZ.Reconstruction
