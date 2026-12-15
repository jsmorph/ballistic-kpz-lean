module

public import KPZ.RoadLower.Mixture
public import KPZ.RoadLower.ArchSizes

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open Penalty Road Barrier ProbabilityTheory
open scoped Witness Classical

variable {D : Box} {Λ n R k : ℕ} {x y : ℤ} {ρ W E p C : ℝ} {F G : Set Inputs}

def flag (D : Box) (ρ : ℝ) : Option D → ℝ
  | none => 1-ρ
  | some _ => ρ/D.card

theorem flag_nonneg (D : Box) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (v : Option D) :
    0 ≤ flag D ρ v := by
  cases v
  · exact sub_nonneg.mpr hρ'
  exact div_nonneg hρ (Nat.cast_nonneg _)

theorem flag_sum (hd : 0 < D.card) (ρ : ℝ) : ∑ v, flag D ρ v = 1 := by
  rw [Fintype.sum_option]
  simp [flag,mul_div_cancel₀ _ (show (D.card:ℝ) ≠ 0 by positivity)]

def marked (Λ n R : ℕ) (D : Box) (h : ℤ) (W E : ℝ) : Option D → Set Inputs
  | none => Set.univ
  | some z => Arch Λ (KPZ.window z R) h n z W E

theorem marked_prob (ha : ArchChance Λ n R W E p) (hp : 0 < p)
    (D : Box) (h : ℤ) (v : Option D) : 0 < (inputs Λ).real (marked Λ n R D h W E v) := by
  cases v with
  | none => simp [marked]
  | some z => exact hp.trans_le (ha h z)

theorem marked_rises (Λ n R : ℕ) (D : Box) (h : ℤ) (W E : ℝ) {Ω : Box}
    (he : ∀ z ∈ D, KPZ.window z R ⊆ Ω) (v : Option D) :
    Rises (strip Ω h n) (marked Λ n R D h W E v) := by
  cases v with
  | none => exact fun _ _ _ _ => Set.mem_univ _
  | some z =>
    exact (arch_rises Λ _ h n z W E).enlarge
      (strip_subset (he _ z.property) le_rfl le_rfl)

theorem separate (he : y ∉ KPZ.window x (2*R)) :
    Disjoint (KPZ.window x R) (KPZ.window y R) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  rw [mem_window] at he hz hz'
  omega

theorem neighbors (x : ℤ) (D : Box) (R : ℕ) :
    (Finset.univ.filter (fun y : D => y.val ∈ KPZ.window x (2*R))).card ≤ 4*R+1 := by
  have h : (Finset.univ.filter (fun y : D => y.val ∈ KPZ.window x (2*R))).card ≤
      (KPZ.window x (2*R)).card :=
    Finset.card_le_card_of_injOn Subtype.val (fun _ hy => (Finset.mem_filter.mp hy).2)
      (fun _ _ _ _ h => Subtype.ext h)
  rw [window_card] at h
  omega

theorem overlap (hF : 0 < (inputs Λ).real F) (hG : p ≤ (inputs Λ).real G) (hp : 0 < p)
    (a : ℝ) :
    a/(inputs Λ).real F * (a/(inputs Λ).real G) * (inputs Λ).real (F ∩ G) ≤ a^2/p := by
  have hG' := hp.trans_le hG
  have h₁ := measureReal_mono (μ := inputs Λ) (Set.inter_subset_left (s := F) (t := G))
  rw [div_mul_div_comm,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hp]
  have h₂ := mul_le_mul h₁ hG hp.le hF.le
  linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg a)]

theorem second_panel (ha : ArchChance Λ n R W E p) (hp : 0 < p)
    (hd : 0 < D.card) (ρ : ℝ) (h : ℤ) :
    pairMass Λ (flag D ρ) (marked Λ n R D h W E) ≤
      1 + ρ^2*(4*R+1)/((D.card:ℝ)*p) := by
  let f := flag D ρ
  let B := marked Λ n R D h W E
  let c := (ρ/D.card)^2/p
  have hc : 0 ≤ c := by unfold c; positivity
  let g (v w : Option D) :=
    f v/(inputs Λ).real (B v) * (f w/(inputs Λ).real (B w)) * (inputs Λ).real (B v ∩ B w)
  have hu (v) : (inputs Λ).real (B v) ≠ 0 := (marked_prob ha hp D h v).ne'
  have he : B none = Set.univ := rfl
  have h₀ (w) : g none w = f none*f w := by
    simp only [g,he,probReal_univ,Set.univ_inter]
    field_simp [hu]
  have h₁ (v) : g v none = f v*f none := by
    simp only [g,he,probReal_univ,Set.inter_univ]
    field_simp [hu]
  have h₂ (v w : D) : g (some v) (some w) ≤ f (some v)*f (some w) +
      if w.val ∈ KPZ.window v (2*R) then c else 0 := by
    split
    · exact (overlap (marked_prob ha hp D h (some v)) (ha h w) hp (ρ/D.card)).trans
        (le_add_of_nonneg_left (by change 0 ≤ ρ/D.card*(ρ/D.card); nlinarith [sq_nonneg (ρ/D.card)]))
    next hw =>
      have h₃ := (arch_rises Λ (KPZ.window v R) h n v W E).independent
        (arch_rises Λ (KPZ.window w R) h n w W E) (strip_disjoint_of_space (separate hw)) Λ
      change (inputs Λ).real (B (some v) ∩ B (some w)) = _ at h₃
      change _ = (inputs Λ).real (B (some v)) * (inputs Λ).real (B (some w)) at h₃
      unfold g
      rw [h₃,add_zero]
      exact le_of_eq (by field_simp [hu])
  have h₃ (v : D) : ∑ w, g (some v) w ≤ f (some v) + (4*R+1:ℝ)*c := by
    rw [Fintype.sum_option,h₁]
    refine le_trans (add_le_add le_rfl (Finset.sum_le_sum fun w _ => h₂ v w)) ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have hh : f none + ∑ w, f (some w) = 1 := by rw [← Fintype.sum_option]; exact flag_sum hd ρ
    have hn : ((Finset.univ.filter (fun w : D => w.val ∈ KPZ.window v (2*R))).card:ℝ) ≤ 4*R+1 :=
      by exact_mod_cast neighbors v D R
    linarith only [mul_le_mul_of_nonneg_right hn hc,congrArg (fun a => f (some v)*a) hh]
  change ∑ v, ∑ w, g v w ≤ _
  rw [Fintype.sum_option]
  refine le_trans (add_le_add le_rfl (Finset.sum_le_sum fun v _ => h₃ v)) ?_
  simp only [h₀,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_coe]
  have hh : f none + ∑ v, f (some v) = 1 := by rw [← Fintype.sum_option]; exact flag_sum hd ρ
  rw [show ∑ w, f w = 1 from flag_sum hd ρ,mul_one,← add_assoc,hh]
  apply le_of_eq
  unfold c
  field_simp

theorem second_bound (ha : ArchChance Λ n R W E p) (hp : 0 < p)
    (hd : 0 < D.card) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hs : (k:ℝ)*ρ^2*(4*R+1) ≤ C*D.card) (j : Fin k → ℤ) :
    ∏ i, pairMass Λ (flag D ρ) (marked Λ n R D (j i) W E) ≤ exp (C/p) := by
  let c := ρ^2*(4*R+1)/((D.card:ℝ)*p)
  have hu : (k:ℝ)*c ≤ C/p := by
    unfold c
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hp]
    linarith only [mul_le_mul_of_nonneg_right hs hp.le]
  have h₁ (i : Fin k) : 0 ≤ pairMass Λ (flag D ρ) (marked Λ n R D (j i) W E) := by
    unfold pairMass
    apply Finset.sum_nonneg
    intro v _
    apply Finset.sum_nonneg
    intro w _
    exact mul_nonneg (mul_nonneg (div_nonneg (flag_nonneg _ hρ hρ' _) measureReal_nonneg)
      (div_nonneg (flag_nonneg _ hρ hρ' _) measureReal_nonneg)) measureReal_nonneg
  calc
    _ ≤ ∏ _i : Fin k, exp c := by
      apply Finset.prod_le_prod₀ (fun i _ => h₁ i)
      intro i _
      exact (second_panel ha hp hd ρ (j i)).trans (by linarith only [add_one_le_exp c])
    _ = exp (k*c) := by rw [← exp_sum]; simp
    _ ≤ _ := exp_le_exp.mpr hu

end
end KPZ.RoadLower
