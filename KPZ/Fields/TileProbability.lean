module

public import KPZ.Fields.Tiles
public import KPZ.Calibration.KernelExtension

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

variable {t : ℝ≥0} {α a b C p δ u P : ℝ}

theorem Q0_shift (t : ℝ≥0) (x y z : ℤ) (ω : Slice) :
    Q0 t x y (relabel (Equiv.addRight z) ω) = Q0 t (x+z) (y+z) ω := by
  simp [Q0,score0,score_shift]

theorem central_shift (t : ℝ≥0) (j : ℤ) (e : ℝ) :
    (clocks t).real {ω | ¬SmallOn (fun x y => Q0 t x y ω) (cell (cellSize t) j) e} ≤
      (clocks t).real {ω | ¬Central t e ω} := by
  let z := j * (cellSize t : ℤ)
  have h (x : ℤ) (hx : x ∈ cell (cellSize t) j) :
      x-z ∈ Finset.Icc (0 : ℤ) (2 * cellSize t) := by
    rw [Finset.mem_Icc]
    rw [cell,Finset.mem_Ico] at hx
    unfold z
    omega
  apply le_trans _ ((relabel_clocks (Equiv.addRight z) t).measureReal_preimage
    (central_measurable t e).compl.nullMeasurableSet).le
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω hh
  apply hω
  intro x hx y hy
  have he := hh _ (h x hx) _ (h y hy)
  rwa [Q0_shift,sub_add_cancel,sub_add_cancel] at he

theorem nearTest_measurable (t : ℝ≥0) (x y : ℤ) (e : ℝ) :
    MeasurableSet {ω | NearTest α t x y e ω} := by
  simp only [NearTest,Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (continuous_abs.measurable.comp
      ((measurable_Q0 _ _ _).sub measurable_const)) measurable_const

private theorem near_shift (t : ℝ≥0) (x y : ℤ) (e : ℝ) :
    (clocks t).real {ω | ¬NearTest α t x y e ω} ≤
      (clocks t).real {ω | ¬NearTest α t 0 (y-x) e ω} := by
  apply le_trans _ ((relabel_clocks (Equiv.addRight x) t).measureReal_preimage
    (nearTest_measurable (α := α) t 0 (y-x) e).compl.nullMeasurableSet).le
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω hh
  apply hω
  simpa [NearTest,Q0_shift,shapeCost] using hh

private theorem one_tile (j : ℤ) (hP : 0 ≤ P)
    (hw : (clocks t).real {ω | ¬Central t a ω} ≤ P)
    (hp : ∀ y : ℤ, (clocks t).real {ω | ¬NearTest α t 0 y a ω} ≤ P) :
    (clocks t).real {ω | ¬Tile α t j a ω} ≤ 6*P := by
  let m := cellSize t
  let E (i : ℤ) := {ω | ¬SmallOn (fun x y => Q0 t x y ω) (cell m i) a}
  let S := corners m 0 ×ˢ corners m j
  let F (p : ℤ × ℤ) := {ω | ¬NearTest α t p.1 p.2 a ω}
  have hS : (S.card : ℝ) ≤ 4 := by
    have h (i : ℤ) : (corners m i).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    exact_mod_cast (show S.card ≤ 4 from by
      rw [Finset.card_product]
      exact Nat.mul_le_mul (h 0) (h j))
  have hF : (clocks t).real (⋃ p ∈ S, F p) ≤ 4*P := by
    apply (measureReal_biUnion_finset_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ S, P := Finset.sum_le_sum fun _ _ => (near_shift _ _ _ _).trans (hp _)
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hS hP
  have hE (i : ℤ) : (clocks t).real (E i) ≤ P := (central_shift _ _ _).trans hw
  have hs : {ω | ¬Tile α t j a ω} ⊆ (E 0 ∪ E j) ∪ ⋃ p ∈ S, F p := by
    intro ω hω
    by_contra hh
    simp only [Set.mem_union,not_or] at hh
    obtain ⟨⟨h1,h2⟩,h3⟩ := hh
    apply hω
    refine ⟨not_not.mp h1,not_not.mp h2,?_⟩
    intro x hx y hy
    exact by_contra fun hn => h3 (Set.mem_iUnion.mpr ⟨(x,y),Set.mem_iUnion.mpr
      ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hn⟩⟩)
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  exact (add_le_add ((measureReal_union_le _ _).trans (add_le_add (hE 0) (hE j)))
    hF).trans_eq (by ring)

theorem larger_error (t : ℝ≥0) {D r : ℝ} (hD : 0 < D) (hDC : D ≤ C)
    (hr : r ≤ p) (hu : 1 ≤ u) :
    D * beta t * u^r ≤ C * beta t * u^p :=
  mul_le_mul (mul_le_mul_of_nonneg_right hDC (beta_pos t).le)
    (rpow_le_rpow_of_exponent_le hu hr) (rpow_nonneg (zero_le_one.trans hu) _)
    (mul_nonneg (hD.le.trans hDC) (beta_pos t).le)

theorem tile_parameters (hw : WindowTail) (hp : RelativePointTail α) :
    ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ → ∀ j : ℤ,
        (clocks t).real {ω | ¬Tile α t j (C * beta t * u^p) ω} ≤ 6 * C * exp (-u) := by
  obtain ⟨C,p,δ,hC,hp',hδ,h₁⟩ := hw
  obtain ⟨D,r,d,hD,_,hd,h₂⟩ := hp
  refine ⟨max C D,max p r,min δ d,lt_max_of_lt_left hC,lt_max_of_lt_left hp',
    lt_min hδ hd,?_⟩
  filter_upwards [h₁,h₂,eventually_ge_atTop 1] with t h₁ h₂ ht u hu hu' j
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hu₁ := hu'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_left _ _))
  have hu₂ := hu'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_right _ _))
  rw [mul_assoc (6 : ℝ)]
  apply one_tile _ (by positivity)
  · apply le_trans _ ((h₁ _ hu hu₁).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le))
    apply measureReal_mono _ (measure_ne_top _ _)
    exact fun _ h g => h (g.mono (larger_error t hC (le_max_left _ _) (le_max_left _ _) hu))
  · intro y
    apply le_trans _ ((h₂ _ hu hu₂ y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le))
    apply measureReal_mono _ (measure_ne_top _ _)
    exact fun _ h g => h fun hv hr => (g hv hr).trans (add_le_add le_rfl
      (larger_error t hD (le_max_right _ _) (le_max_right _ _) hu))

def AllTiles (α : ℝ) (t : ℝ≥0) (C p u : ℝ) (ω : Slice) : Prop :=
  ∀ j ∈ startCells t 2, Tile α t j (C * beta t * (cellParameter u j)^p) ω

theorem all_tiles (hw : WindowTail) (hp : RelativePointTail α) :
    ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ →
        (clocks t).real {ω | ¬AllTiles α t C p u ω} ≤
          (6 * C * ∑' j, cellWeightTail j) * exp (-u) := by
  obtain ⟨C,p,d,hC,hp',hd,h⟩ := tile_parameters hw hp
  refine ⟨C,p,min (d/2) (1/2),hC,hp',by positivity,?_⟩
  filter_upwards [h,cellParameter_limit zero_lt_one (by norm_num : (0 : ℝ) < 2) hd]
    with t ht hl u hu hu'
  let F (j : ℤ) := {ω | ¬Tile α t j (C * beta t * (cellParameter u j)^p) ω}
  have hs : {ω | ¬AllTiles α t C p u ω} ⊆ ⋃ j ∈ startCells t 2, F j := by
    intro ω hω
    by_contra he
    apply hω
    exact fun j hj => by_contra fun h' => he
      (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,h'⟩⟩)
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ j ∈ startCells t 2, 6*C * exp (-u) * cellWeightTail j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_assoc _ (exp (-u)),← cellParameter_exp]
      exact ht _ (hu.trans (cellParameter_ge _ _)) ((hl u hu').2 j hj) j
    _ = 6*C * exp (-u) * ∑ j ∈ startCells t 2, cellWeightTail j := by rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_right_comm (6*C) (∑' j, cellWeightTail j)]
      exact mul_le_mul_of_nonneg_left (cellWeightTail_summable.sum_le_tsum _
        (fun _ _ => cellWeightTail_nonneg _)) (by positivity)

end
end KPZ.Fields
