module

public import KPZ.Junction.Residues
public import KPZ.Comparison.Independent

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty KPZ.Lattice Comparison ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z W : Point → Ω → ℝ}

theorem iid_upRight (hZ : ∀ y, Measurable (Z y)) (hW : ∀ y, Measurable (W y))
    (hi : iIndepFun Z μ) (hj : iIndepFun W μ) (he : ∀ y, μ.map (Z y) = μ.map (W y))
    (n : ℕ) :
    ∫ ω, upRight n (fun y => Z y ω) ∂μ = ∫ ω, upRight n (fun y => W y ω) ∂μ := by
  have h₁ : Measurable (fun ω y => Z y ω) := Measurable.of_eval hZ
  have h₂ : Measurable (fun ω y => W y ω) := Measurable.of_eval hW
  have h₃ : Measurable (upRight n) := measurable_upRight
    (Z := fun y (f : Point → ℝ) => f y) (fun y => measurable_pi_apply y) n
  rw [← integral_map h₁.aemeasurable h₃.aestronglyMeasurable,
    ← integral_map h₂.aemeasurable h₃.aestronglyMeasurable,
    hi.map_fun_eq_infinitePi_map hZ,hj.map_fun_eq_infinitePi_map hW,funext he]

variable [IsProbabilityMeasure μ] {R : ℕ} {C D M : ℝ}

theorem transfer_bestList (hR : RangeBound μ Z R)
    (hZ : ∀ y, Measurable (Z y)) (hn : ∀ y ω, 0 ≤ Z y ω)
    (hb : ∀ y ω, Z y ω ≤ M) (he : ∀ x y, μ.map (Z x) = μ.map (Z y))
    {f : Point → Point} (hf : Pairwise (fun x y => R < distance (f x) (f y)))
    (hc : 0 < C)
    (hu : ∀ᶠ n : ℕ in atTop, ∫ ω, upRight n (fun y => Z (f y) ω) ∂μ ≤ C*n+D)
    (z : Point) (L b : ℕ) :
    Integrable (fun ω => bestList z L b (fun y => Z y ω)) μ ∧
      ∫ ω, bestList z L b (fun y => Z y ω) ∂μ ≤
        b*(R+1:ℝ)^2*(1048576*C*(8*L+1)) := by
  let G (i : Class R) (ω : Ω) := greedy (shrink R z) (2*L) (fun y => Z (expand R i y) ω)
  have hG (i : Class R) : Integrable (G i) μ :=
    greedy_integrable (Z := fun y => Z (expand R i y)) (fun _ => hZ _)
      (fun _ => hb _) _ _
  have hs := (integrable_finsetSum Finset.univ (f := G) (fun i _ => hG i)).const_mul (b:ℝ)
  have ha (ω : Ω) := split_bestList R (fun y => hn y ω) z L b
  have hm := hs.mono_nonneg (measurable_bestList hZ z L b).aestronglyMeasurable
    (Eventually.of_forall (fun ω => bestList_nonneg (fun y => hn y ω) z L b))
    (Eventually.of_forall ha)
  refine ⟨hm,(integral_mono hm hs ha).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum _ (f := G) (fun i _ => hG i)]
  have h (i : Class R) : ∫ ω, G i ω ∂μ ≤ 1048576*C*(4*((2*L:ℕ):ℝ)+1) := by
    refine greedy_bound (Z := fun y => Z (expand R i y)) (D := D) (fun _ => hZ _) (fun _ => hn _)
      (fun _ => hb _) (residue_indep hR i) (fun _ _ => he _ _) hc ?_ _ _
    filter_upwards [hu] with n h
    exact (iid_upRight (fun _ => hZ _) (fun _ => hZ _) (residue_indep hR i)
      (separated_indep hR hf) (fun _ => he _ _) n).le.trans h
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg b)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Class]
  exact le_of_eq (by ring)

def savingListBound (J P T : ℕ) : ℝ :=
  ((2*savingRadius P T:ℕ)+1:ℝ)^2 * (8388608*(chainBound P * (4*timeSpacing J P T+1)))

theorem savingListBound_pos (J P T : ℕ) : 0 < savingListBound J P T := by
  have := chainBound_pos P
  unfold savingListBound
  positivity

theorem Setup.saving_list (c : Setup) {J P T : ℕ}
    (hs : Spacing J P) (ht : 0 < T) (z : Point) (L b : ℕ) :
    Integrable (fun ω => bestList z L b (fun y => c.saving P T y ω)) (Road.inputs c.Λ) ∧
      ∫ ω, bestList z L b (fun y => c.saving P T y ω) ∂Road.inputs c.Λ ≤
        b*savingListBound J P T*(L+1) := by
  let A := timeSpacing J P T
  let B := spatialSpacing P T
  let C := chainBound P * (4*A+1)
  have hB : 2*savingRadius P T < B := Nat.lt_succ_self _
  have hA : 2*savingRadius P T < A := by unfold A timeSpacing spatialSpacing; omega
  have hk : 0 < C := mul_pos (chainBound_pos _) (by positivity)
  have hu (n : ℕ) :
      ∫ ω, upRight n (fun y => c.saving P T (diagonal A B 0 y) ω) ∂Road.inputs c.Λ ≤ C*n+C := by
    have h := c.upRight_saving hs ht (A := A) (B := B) le_rfl 0 n
    rwa [mul_add,mul_one] at h
  obtain ⟨M,_,hm⟩ := c.saving_bounded T
  obtain ⟨hi,hb⟩ := transfer_bestList (c.saving_range P T)
    (c.saving_measurable P T) (c.saving_nonneg P T) (hm P) (c.saving_map P T)
    (fun _ _ h => diagonal_far hA hB 0 h) hk (Eventually.of_forall hu) z L b
  refine ⟨hi,hb.trans ?_⟩
  change _ ≤ b * (((2*savingRadius P T:ℕ)+1:ℝ)^2 * (8388608*C)) * (L+1)
  calc
    _ ≤ (b:ℝ)*((2*savingRadius P T:ℕ)+1:ℝ)^2*(1048576*C*(8*L+8)) := by gcongr; norm_num
    _ = _ := by ring

end
end KPZ.Junction
