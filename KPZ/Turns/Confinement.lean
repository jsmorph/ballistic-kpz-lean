module

public import KPZ.Turns.Walls

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

variable {n : ℕ} {a b x y : ℤ} {z C L : ℝ} {D : Box} {S U : Set ℤ}

def endLoss (C L : ℝ) := -(3+2*C+L)

theorem right_wall (hz : 0 ≤ z) (hz' : z*speed ≤ 1)
    (hx : ∀ u ∈ S, Intervenes u x b)
    (h₁ : meanFree D n z S {x} ≤ factor C) (h₂ : meanFree D n z {b} U ≤ factor C)
    (h : meanFree D n z {x} {b} ≤ factor (endLoss C L)) :
    factor (z*speed)*(meanFree D n z S {b} * meanFree D n z {b} U) ≤ factor (-L-1) := by
  have hc : ∀ u ∈ S, ∀ v ∈ ({b}:Set ℤ), Intervenes u x v := by
    intro u hu v hv
    obtain rfl : v=b := hv
    exact hx u hu
  have he := (meanFree_cut D n hz hc).trans (mul_le_mul_right (mul_le_mul' h₁ h) _)
  apply (mul_le_mul_right (mul_le_mul' he h₂) _).trans
  simp only [← factor_add,endLoss]
  exact factor_mono (by linarith)

theorem left_wall (hz : 0 ≤ z) (hz' : z*speed ≤ 1)
    (hy : ∀ v ∈ U, Intervenes a y v)
    (h₁ : meanFree D n z S {a} ≤ factor C) (h₂ : meanFree D n z {y} U ≤ factor C)
    (h : meanFree D n z {a} {y} ≤ factor (endLoss C L)) :
    factor (z*speed)*(meanFree D n z S {a} * meanFree D n z {a} U) ≤ factor (-L-1) := by
  have hc : ∀ u ∈ ({a}:Set ℤ), ∀ v ∈ U, Intervenes u y v := by
    intro u hu
    obtain rfl : u=a := hu
    exact hy
  have he := (meanFree_cut D n hz hc).trans (mul_le_mul_right (mul_le_mul' h h₂) _)
  apply (mul_le_mul_right (mul_le_mul' h₁ he) _).trans
  simp only [← factor_add,endLoss]
  exact factor_mono (by linarith)

theorem both_walls (L : ℝ) :
    factor (-L-1) + factor (-L-1) ≤ factor (-L) := by
  have he : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  unfold factor
  rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  rw [exp_sub,← add_div,div_le_iff₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left he (exp_pos (-L)).le]

theorem confined (hz : 0 ≤ z) (hz' : z*speed ≤ 1)
    (ha' : a ≤ y) (hb' : x ≤ b)
    (hS : S ⊆ Set.Icc a x) (hU : U ⊆ Set.Icc y b)
    (hc : ∀ D : Box, ∀ P : Set ℤ, ∀ u : ℤ, meanFree D n z P {u} ≤ factor C ∧
      meanFree D n z {u} P ≤ factor C)
    (hd : ∀ D : Box, meanFree D n z {a} {y} ≤ factor (endLoss C L) ∧
      meanFree D n z {x} {b} ≤ factor (endLoss C L)) :
    meanFixed D n z S U ≤ meanFixed (Finset.Icc a b) n z S U + factor (-L) := by
  let E := D ∪ Finset.Icc a b
  have his : S ⊆ Set.Icc a b := hS.trans (Set.Icc_subset_Icc_right hb')
  apply (meanFixed_mono (show D ⊆ E from Finset.subset_union_left) _ _ _ _).trans
  apply (mean_walls hz his (show Finset.Icc a b ⊆ E from Finset.subset_union_right)).trans
  apply add_le_add_right
  apply le_trans _ (both_walls L)
  apply add_le_add
  · exact left_wall hz hz' (fun v hv => Or.inl ⟨ha',(hU hv).1⟩)
      (hc E _ _).1 (hc E _ _).2 (hd E).1
  exact right_wall hz hz' (fun u hu => Or.inl ⟨(hS hu).2,hb'⟩)
    (hc E _ _).1 (hc E _ _).2 (hd E).2

theorem Flat.closed (F : Flat α) {ζ θ u : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1) (hθ : 0 < θ) (hu : 0 < u) :
    ∀ᶠ i : ℕ in F.l, ∀ n : ℕ, δ*2^i ≤ (n:ℝ) → n ≤ T*duration i →
      ∃ (a b w : ℤ) (S U : Set ℤ), 0 < w ∧ (w:ℝ) ≤ ζ*Dyad.radius α i ∧
        S ⊆ Set.Icc a (a+w) ∧ U ⊆ Set.Icc (b-w) b ∧
        factor (-u) < meanFixed (Finset.Icc a b) n (θ/amplitude α i) S U := by
  obtain ⟨η,hη,hs⟩ := F.strong_panel hT hδ hζ hζ' hθ (show 0 < u/4 by positivity)
  obtain ⟨C,_,hc⟩ := F.free_bound hT hθ
  obtain ⟨L,_,hr⟩ := reserve (half_pos hu)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hr
  filter_upwards [hs,F.eventually hc,F.weight_small hT hθ hη (endLoss C L),
    F.eventually ((amplitude_large F.alpha).eventually_ge_atTop (θ*speed))]
    with i hs hc hh hi n hn hn'
  obtain ⟨w,d,j,D,hw,hd,hw',hl,h⟩ := hs n hn hn'
  let a := j*w
  let b := (j+d+1)*w
  let z := θ/amplitude α i
  have hW := Dyad.radius_pos α i
  have ha := amplitude_pos α i
  have hz : 0 < z := div_pos hθ ha
  have hz' : z*speed ≤ 1 := by
    unfold z
    rw [div_mul_eq_mul_div,div_le_iff₀ ha,one_mul]
    exact hi
  have hS : cell w j ⊆ Set.Icc a (a+w) := by
    intro x hx
    exact ⟨hx.1,hx.2.le.trans (by unfold a; exact le_of_eq (by ring))⟩
  have hU : cell w (j+d) ⊆ Set.Icc (b-w) b := by
    intro x hx
    exact ⟨le_trans (by unfold b; exact le_of_eq (by ring)) hx.1,hx.2.le⟩
  refine ⟨a,b,w,_,_,hw,hw',hS,hU,?_⟩
  by_contra! he
  have h₁ : b-w-a=d*w := by unfold b a; ring
  have h₂ : b-(a+w)=d*w := by unfold b a; ring
  have h₃ := mul_pos hd hw
  have h₄ : a ≤ b-w := by omega
  have h₅ : a+w ≤ b := by omega
  have hc' : ∀ D : Box, ∀ P : Set ℤ, ∀ x : ℤ, meanFree D n z P {x} ≤ factor C ∧
      meanFree D n z {x} P ≤ factor C := fun D P x =>
    ⟨hc n hn' D _ _ (Or.inr (short_singleton hW.le x)),
     hc n hn' D _ _ (Or.inl (short_singleton hW.le x))⟩
  have hg : ∀ (D : Box) (x y : ℤ), y-x=d*w →
      meanFree D n z {x} {y} ≤ factor (endLoss C L) := by
    intro D x y hy
    apply hh n hn' D
    rw [← Int.cast_sub,hy,Int.cast_mul]
    exact hl.trans (le_abs_self _)
  rw [show 2*(u/4)=u/2 by ring] at h
  exact h.not_ge ((confined hz.le hz' h₄ h₅ hS hU hc'
    (fun E => ⟨hg E _ _ h₁,hg E _ _ h₂⟩)).trans ((add_le_add_left he _).trans hr))

end
end KPZ.Turns
