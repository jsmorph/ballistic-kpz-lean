module

public import KPZ.Tests.Uniform

@[expose] public section

namespace KPZ.Tests

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → ℝ} {M : ℝ} {p n : ℕ}

theorem int_power (hm : Measurable Z) (hn : ∀ ω, 0 ≤ Z ω)
    (hb : ∀ ω, Z ω ≤ M) (p : ℕ) : Integrable (fun ω => Z ω^p) μ :=
  (integrable_const (M^p)).mono_nonneg (hm.pow_const p).aestronglyMeasurable
    (ae_of_all _ (fun ω => pow_nonneg (hn ω) _))
    (ae_of_all _ (fun ω => pow_le_pow_left₀ (hn ω) (hb ω) _))

theorem power_moment (hn : ∀ ω, 0 ≤ Z ω) (hi : Integrable (fun ω => Z ω^p) μ)
    (ht : ∀ u, 0 < u → μ.real {ω | u ≤ Z ω} ≤ M/u^n)
    (hp : 0 < p) (hk : 2*p ≤ n) : ∫ ω, Z ω^p ∂μ ≤ 1 + 2*max M 1 := by
  have hw (u : ℝ) (hu : 0 < u) : μ.real {ω | u ≤ Z ω} ≤ max M 1/u^(2*p) := by
    rcases le_total u 1 with h|h
    · apply measureReal_le_one.trans
      rw [one_le_div (by positivity)]
      exact (pow_le_one₀ hu.le h).trans (le_max_right _ _)
    apply (ht u hu).trans
    exact (div_le_div_of_nonneg_right (le_max_left M (1:ℝ)) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ h hk))
  exact (Tail.pow hw hn hp).mean hi (by positivity)

theorem power_sum (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ f i) (p : ℕ) :
    (∑ i ∈ s, f i)^p ≤ ((s.card:ℝ)^p/s.card) * ∑ i ∈ s, (f i)^p := by
  have h : 0 < (s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hw : ∑ _ ∈ s, (s.card:ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ h.ne']
  have hx := (convexOn_pow (𝕜 := ℝ) p).map_sum_le (p := f) (fun _ _ => by positivity) hw hn
  simp only [smul_eq_mul,← Finset.mul_sum,mul_pow,inv_pow] at hx
  rw [← div_eq_inv_mul,div_le_iff₀ (by positivity)] at hx
  exact hx.trans_eq (by ring)

omit [IsProbabilityMeasure μ] in
theorem sum_moment {F : ι → Ω → ℝ} {a : ℝ} (s : Finset ι) (hs : s.Nonempty)
    (ha : 0 ≤ a) (hn : ∀ i ω, 0 ≤ F i ω) (hi : ∀ i, Integrable (fun ω => F i ω^p) μ)
    (hb : ∀ i, ∫ ω, F i ω^p ∂μ ≤ M) :
    ∫ ω, (a * ∑ i ∈ s, F i ω)^p ∂μ ≤ (a*s.card)^p * M := by
  have h : 0 < (s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  let b := a^p*((s.card:ℝ)^p/s.card)
  have hg := (integrable_finsetSum s (f := fun i ω => F i ω^p) (fun i _ => hi i)).const_mul b
  have he (ω : Ω) : (a * ∑ i ∈ s, F i ω)^p ≤ b * ∑ i ∈ s, F i ω^p := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (power_sum s hs _ (fun i _ => hn i ω) p)
      (pow_nonneg ha _)).trans_eq (mul_assoc _ _ _).symm
  have hx (ω : Ω) := pow_nonneg (mul_nonneg ha (Finset.sum_nonneg
    (s := s) (fun i _ => hn i ω))) p
  refine (integral_mono_of_nonneg (ae_of_all _ hx) hg (ae_of_all _ he)).trans ?_
  rw [integral_const_mul,integral_finsetSum _ (f := fun i ω => F i ω^p) (fun i _ => hi i)]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ M (fun i _ => hb i))
    (show 0 ≤ b by unfold b; positivity)).trans
  rw [nsmul_eq_mul]
  exact le_of_eq (by unfold b; field_simp; ring)

def lightMoment (P : ℕ) : ℝ := 1 + 2*max (lightBound P) 1

theorem lightMoment_pos (P : ℕ) : 0 < lightMoment P := by unfold lightMoment; positivity

variable {J P T : ℕ} {w : List Point} {x y : Point}

theorem light_int (c : Setup) (P p : ℕ) (x : Point) :
    Integrable (fun ω => c.light P x ω^p) (inputs c.Λ) := by
  obtain ⟨D,hD⟩ := c.light_bounded P
  exact int_power (c.light_measurable _ _) (c.light_nonneg _ _) (hD _) _

theorem light_moment (c : Setup) (P : ℕ) (x : Point) (hp : 0 < p) (hk : p ≤ 16) :
    ∫ ω, c.light P x ω^p ∂inputs c.Λ ≤ lightMoment P :=
  power_moment (c.light_nonneg _ _) (light_int _ _ _ _)
    (n := 32) (fun _ hu => c.light_tail _ _ hu) hp (by omega)

theorem plan_nodup (hw : Plan J x y w) : w.Nodup :=
  hw.ordered.imp fun h he => h.2.ne (congrArg Prod.fst he)

theorem plan_card (hw : Plan J x y w) :
    w.toFinset.card ≤ 2*(y.1-x.1).toNat+1 := by
  have hl := Lattice.length_le x w
  have := hw.valid.1
  exact ((Lattice.tour_list x w).mono (show Lattice.length x w ≤
    2*(y.1-x.1).toNat by omega)).card

theorem charge_measurable (c : Setup) (P : ℕ) (hw : Plan J x y w) :
    Measurable (c.chargeList P w) := by
  unfold Setup.chargeList
  simp_rw [← List.sum_toFinset _ (plan_nodup hw)]
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => c.light_measurable _ _)

theorem charge_bounded (c : Setup) (P : ℕ) (hw : Plan J x y w) :
    ∃ M, ∀ ω, c.chargeList P w ω ≤ M := by
  obtain ⟨M,hM⟩ := c.light_bounded P
  refine ⟨2*joinBound P*(w.toFinset.card • M), fun ω => ?_⟩
  rw [Setup.chargeList,← List.sum_toFinset _ (plan_nodup hw)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ (fun _ _ => hM _ _))
    (mul_nonneg (by norm_num) (joinBound_pos _).le)

theorem charge_int (c : Setup) (P p : ℕ) (hw : Plan J x y w) :
    Integrable (fun ω => c.chargeList P w ω^p) (inputs c.Λ) := by
  obtain ⟨M,hM⟩ := charge_bounded c P hw
  exact int_power (charge_measurable _ _ hw) (c.chargeList_nonneg _ _) hM _

theorem charge_moment (c : Setup) (P : ℕ) (hw : Plan J x y w)
    (hp : 0 < p) (hk : p ≤ 16) :
    ∫ ω, c.chargeList P w ω^p ∂inputs c.Λ ≤
      (2*joinBound P*(2*((y.1-x.1).toNat:ℝ)+1))^p * lightMoment P := by
  unfold Setup.chargeList
  simp_rw [← List.sum_toFinset _ (plan_nodup hw)]
  have hs : w.toFinset.Nonempty := ⟨x,List.mem_toFinset.mpr hw.endpoints.1⟩
  have hj := joinBound_pos P
  have hl := lightMoment_pos P
  apply (sum_moment (F := c.light P) w.toFinset hs (show 0 ≤ 2*joinBound P by positivity)
    (c.light_nonneg P) (light_int c P p) (fun i => light_moment _ _ i hp hk)).trans
  have h := plan_card hw
  gcongr
  exact_mod_cast h

theorem charge_integrable (c : Setup) (P : ℕ) (hw : Plan J x y w) :
    Integrable (c.chargeList P w) (inputs c.Λ) := by
  simpa only [pow_one] using charge_int c P 1 hw

def roadBudget (P : ℕ) : ℝ := 6*joinBound P*lightMoment P

theorem roadBudget_pos (P : ℕ) : 0 < roadBudget P := by
  have := lightMoment_pos P
  have := joinBound_pos P
  unfold roadBudget
  positivity

theorem charge_mean (c : Setup) (P : ℕ) (hw : Plan J x y w) :
    ∫ ω, c.chargeList P w ω ∂inputs c.Λ ≤ roadBudget P*((y.1-x.1).toNat+1:ℝ) := by
  have ht := charge_moment c P hw (p := 1) (by decide) (by decide)
  have hh := mul_pos (joinBound_pos P) (lightMoment_pos P)
  simp only [pow_one] at ht
  apply ht.trans
  unfold roadBudget
  linarith [mul_nonneg hh.le (Nat.cast_nonneg (α := ℝ) (y.1-x.1).toNat)]

theorem backup_fourth (c : Setup) (hs : Spacing J P) (ht : 3*P+2 ≤ T) :
    ∃ w, Plan J 0 (finish T 0) w ∧
      ∫ ω, c.chargeList P w ω^4 ∂inputs c.Λ ≤ (6*joinBound P*T)^4 * lightMoment P := by
  obtain ⟨w,hw⟩ := backup_plan hs ht
  refine ⟨w,hw,(charge_moment c P hw (by decide) (by decide)).trans ?_⟩
  simp only [finish,Prod.fst_zero,sub_zero,Int.toNat_natCast]
  have hj := joinBound_pos P
  have hl := lightMoment_pos P
  apply mul_le_mul_of_nonneg_right _ hl.le
  apply pow_le_pow_left₀ (by positivity)
  have hT : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  linarith [mul_le_mul_of_nonneg_left hT hj.le]

end
end KPZ.Tests
