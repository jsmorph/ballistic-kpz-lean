module

public import KPZ.Lower.Truncate

@[expose] public section

namespace KPZ.Lower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Junction Tests Hull Realize KPZ.Lattice

variable {P L : ℕ} {A p : ℝ}

def highMean (P : ℕ) := 48*((2*Junction.radius P:ℕ)+1)^2*Real.sqrt (lightBound P)

theorem highMean_pos (P : ℕ) : 0 < highMean P := by
  have := lightBound_pos P
  unfold highMean
  positivity

theorem high_failure (c : Setup) (P : ℕ) (z : Point) (L : ℕ) (hA : 0 < A) :
    (inputs c.Λ).real {ω | (L:ℝ)+1 ≤ bestList z L 1
      (fun y => high A (c.light P y ω))} ≤ highMean P/A^15 := by
  obtain ⟨hi,he⟩ := (c.light_range P).sparse_high (k := 15) (c.light_measurable P)
    (lightBound_pos P).le hA (by decide) (fun y u hu => c.light_tail P y hu) z L 1
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < L+1 by positivity)).mp
  have hn (ω : Inputs) := bestList_nonneg (fun y => high_nonneg hA.le (c.light P y ω)) z L 1
  apply (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hi _).trans
  exact he.trans_eq (by rw [highMean,Nat.cast_one]; ring)

theorem split_light (c : Setup) (P : ℕ) (z : Point) (L : ℕ) (hA : 0 ≤ A) (ω : Inputs) :
    maximum (ball z L) z L (fun y => c.light P y ω) ≤
      maximum (ball z L) z L (fun y => capped c P A y ω) +
        bestList z L 1 (fun y => high A (c.light P y ω)) := by
  let f (y : Point) := capped c P A y ω
  let g (y : Point) := high A (c.light P y ω)
  have h (y : Point) : c.light P y ω ≤ (f+g) y := by
    simp only [Pi.add_apply,f,g,capped,high]
    split
    · exact le_add_of_nonneg_left (le_min (c.light_nonneg _ _ _) hA)
    next he => rw [min_eq_left (le_of_not_gt he),add_zero]
  exact (maximum_mono (Finset.Subset.refl _) (fun y _ => h y) _ _).trans
    ((maximum_add _ _ _ f g).trans (add_le_add le_rfl
      (maximum_list (fun _ => le_rfl) (fun _ => high_nonneg hA _))))

theorem light_cutoff (P : ℕ) (hp : 0 < p) :
    ∃ A > (0:ℝ), highMean P/A^15 ≤ p := by
  let A := max 1 (highMean P/p)
  have hA : 1 ≤ A := le_max_left _ _
  have ha : 0 < A := zero_lt_one.trans_le hA
  refine ⟨A,ha,(div_le_iff₀' (by positivity)).mpr ?_⟩
  apply (div_le_iff₀ hp).mp
  exact (le_max_right _ _).trans (le_self_pow₀ hA (by decide))

theorem uniform_maximum (P : ℕ) (hp : 0 < p) :
    ∀ᶠ L : ℕ in atTop, ∀ c : Setup, ∀ z : Point,
      (inputs c.Λ).real {ω | (capBound P+1)*(L+1) <
        maximum (ball z L) z L (fun y => c.light P y ω)} ≤ p := by
  obtain ⟨A,hA,hM⟩ := light_cutoff P (half_pos hp)
  filter_upwards [eventual_small (Fintype.card (Color P)*A^2) (half_pos hp)] with L hL
  intro c z
  have hc := (capped_failure c P z L hA.le).trans
    (show Fintype.card (Color P)*(A^2/(L+1)) ≤ p/2 by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [hL,hp])
  have hh := (high_failure c P z L hA).trans hM
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hc hh).trans_eq (add_halves p)))
  intro ω hω
  by_contra he
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_lt,not_le] at he
  simp only [Set.mem_ofPred_eq] at hω
  linarith only [hω,he.1,he.2,split_light c P z L hA.le ω]

def lightRate (P : ℕ) := 2*(capBound P+1)

def totalLight (c : Setup) (P : ℕ) (z : Point) (L : ℕ) (ω : Inputs) :=
  bestList z L 1 (fun y => c.light P y ω)

theorem lightRate_pos (P : ℕ) : 0 < lightRate P := by
  have := capBound_nonneg P
  unfold lightRate
  positivity

theorem uniform_light (P : ℕ) (hp : 0 < p) :
    ∀ᶠ L : ℕ in atTop, ∀ c : Setup, ∀ z : Point,
      (inputs c.Λ).real {ω | lightRate P*(L+1) < totalLight c P z L ω} ≤ p := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (uniform_maximum P hp)
  filter_upwards [eventually_ge_atTop N] with L hl
  intro c z
  apply (measureReal_mono _ (measure_ne_top _ _)).trans (hN (2*L) (by omega) c z)
  intro ω hω
  have h := bestList_le (z := z) (L := L) (b := 1) (f := fun y => c.light P y ω)
    (fun _ => c.light_nonneg _ _ _)
  rw [Nat.cast_one,one_mul] at h
  simp only [Set.mem_ofPred_eq,lightRate,totalLight,Nat.cast_mul,Nat.cast_ofNat] at hω ⊢
  linarith only [hω,h,capBound_nonneg P]

end
end KPZ.Lower
