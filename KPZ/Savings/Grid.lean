module

public import KPZ.Savings.Separated

@[expose] public section

namespace KPZ.Savings

open Penalty Comparison Junction KPZ.Lattice
noncomputable section

open MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {D L : ℕ} {k z : Point} {A B M : ℝ}

variable {C : ℝ}

structure Grid (μ : Measure Ω) (Z : Point → Ω → ℝ) (B C M : ℝ) : Prop where
  measurable : ∀ x, Measurable (Z x)
  bounded : ∀ x ω, Z x ω ∈ Set.Icc 0 B
  independent : iIndepFun Z μ
  tail : ∀ x u, 0 < u → μ.real {ω | u ≤ Z x ω} ≤ M/u^2
  positive : 0 < C
  mean : ∀ (e : Point ≃ Point) (z : Point) (n : ℕ),
    ∫ ω, greedy z n (fun y => Z (e y) ω) ∂μ ≤ C*(n+1)

def gridBound (J P T : ℕ) :=
  4194304 * (chainBound P * (4*timeSpacing J P T+1))

theorem gridBound_pos (J P T : ℕ) : 0 < gridBound J P T := by
  have := chainBound_pos P
  unfold gridBound
  positivity

theorem saving_grid (c : Setup) {J P T : ℕ} (hs : Spacing J P) (ht : 0 < T) :
    ∃ B : ℝ, ∀ i : Junction.Class (2*savingRadius P T),
      Grid (Road.inputs c.Λ) (fun y => c.saving P T (expand _ i y)) B
        (gridBound J P T) (savingBound J P T) := by
  obtain ⟨B,_,hb⟩ := c.saving_bounded T
  let A := timeSpacing J P T
  let W := spatialSpacing P T
  let C := chainBound P * (4*A+1)
  have hW : 2*savingRadius P T < W := Nat.lt_succ_self _
  have hA : 2*savingRadius P T < A := by unfold A timeSpacing spatialSpacing; omega
  have hc : 0 < C := mul_pos (chainBound_pos _) (by positivity)
  refine ⟨B,fun i => ⟨fun _ => c.saving_measurable _ _ _,
    fun _ _ => ⟨c.saving_nonneg _ _ _ _,hb _ _ _⟩,residue_indep (c.saving_range _ _) i,
    fun _ _ => c.saving_tail hs ht _,gridBound_pos _ _ _,?_⟩⟩
  intro e z n
  let Z (y : Point) := c.saving P T (expand _ i (e y))
  have hi : iIndepFun Z (Road.inputs c.Λ) :=
    (residue_indep (c.saving_range P T) i).precomp e.injective
  have hm (y) : Measurable (Z y) := c.saving_measurable _ _ _
  have hu (m : ℕ) : ∫ ω, upRight m (fun y => Z y ω) ∂Road.inputs c.Λ ≤ C*m+C := by
    apply (iid_upRight hm (fun _ => c.saving_measurable _ _ _) hi
      (c.saving_diagonal_indep hA hW 0) (fun _ => c.saving_map _ _ _ _) m).le.trans
    have h := c.upRight_saving hs ht (A := A) (B := W) le_rfl 0 m
    rwa [mul_add,mul_one] at h
  apply (greedy_bound hm (fun _ => c.saving_nonneg _ _ _) (fun _ => hb _ _) hi
    (fun _ _ => c.saving_map _ _ _ _) hc (Eventually.of_forall hu) z n).trans
  change _ ≤ 4194304*C*(n+1)
  linarith

theorem Grid.integrable (h : Grid μ Z B C M) (e : Point ≃ Point) (z : Point) (n : ℕ) :
    Integrable (fun ω => greedy z n (fun y => Z (e y) ω)) μ :=
  greedy_integrable (Z := fun y => Z (e y)) (fun _ => h.measurable _)
    (fun _ _ => (h.bounded _ _).2) _ _

theorem Grid.eventual (h : Grid μ Z B C M) (e : Point ≃ Point) (z : Point) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, greedy z n (fun y => Z (e y) ω) ≤ 3*C*(n+1) := by
  let W := fun y => Z (e y)
  have hi : iIndepFun W μ := h.independent.precomp e.injective
  have hr : RangeBound μ W 0 := fun S _ =>
    hi.precomp (g := fun y : S => y.val) Subtype.val_injective
  have he (i : Lattice.Class 0) (n : ℕ) : classWeight W i z n =
      (fun ω => greedy z n (fun y => Z (e y) ω)) := by
    have hs : sites 0 i z n = ball z n := Finset.filter_true_of_mem fun _ _ =>
      Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    unfold classWeight
    rw [hs]
    rfl
  have hu (i : Lattice.Class 0) (n : ℕ) :
      ∫ ω, classWeight W i z n ω ∂μ ≤ C*(n+1) := by rw [he]; exact h.mean e z n
  filter_upwards [hr.eventual_classes (fun _ => h.measurable _)
    (fun _ => h.bounded _) h.positive.le hu h.positive] with ω hω
  filter_upwards [hω] with n hn
  simpa only [he,show 2*C+C = 3*C by ring] using hn (0,0)

end
end KPZ.Savings
