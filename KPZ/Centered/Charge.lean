module

public import KPZ.Centered.Row

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Fields.Contact PressureBlocks PressureBlocks.Dyad Real

variable {a c C u d D K α : ℝ} {t : ℝ≥0} {n j : ℕ} {w i l : ℤ} {ω : Slice}

def Charge (t : ℝ≥0) (α : ℝ) (j : ℕ) (D K u : ℝ) (ω : Slice) : Prop :=
  ∀ x y : ℤ, |(x:ℝ)| ≤ D * spatialWidth t → passageScore x y ω ≠ ⊥ →
    -(K * (u + (t:ℝ)/2^j) * amplitude α j) ≤ Q0 t x y ω ∧
      (K*t*angle α j ≤ |(y:ℝ)-x| →
        t * price α j ≤ Q0 t x y ω + K*u*amplitude α j)

def coefficient (C c : ℝ) :=
  max (max 1 (multiplier C c)) (1 + 2*(multiplier C c+4)/c)

theorem coefficient_ge (C c : ℝ) : 1 ≤ coefficient C c :=
  (le_max_left _ _).trans (le_max_left _ _)

private theorem threshold_bounds (hc : 0 < c) (hd : 1 ≤ d)
    (hu : 1 ≤ u) (ha : 0 < a) (i l : ℤ) (C : ℝ) :
    -(coefficient C c * (u+d) * a) ≤ threshold C c a u d i l ∧
    (coefficient C c*d ≤ |(l:ℝ)-i|+1 →
      d*a ≤ threshold C c a u d i l + coefficient C c*u*a) := by
  let K := coefficient C c
  have hk : 1 ≤ K := coefficient_ge _ _
  have he : multiplier C c ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hu' : 0 ≤ u := by linarith
  have hd' : 0 ≤ d := by linarith
  have h₁ : u ≤ coefficient C c*u := le_mul_of_one_le_left hu' hk
  have h₂ : multiplier C c*d ≤ coefficient C c*d := mul_le_mul_of_nonneg_right he hd'
  have h₃ := mul_nonneg hc.le (abs_nonneg ((l:ℝ)-i))
  constructor
  · rw [threshold,← neg_mul]
    apply le_trans (b := (c/2*|(l:ℝ)-i|-(u+multiplier C c*d))/4*a)
    · apply mul_le_mul_of_nonneg_right _ ha.le
      have h₄ : d ≤ coefficient C c*d := le_mul_of_one_le_left hd' hk
      linarith only [h₁,h₂,h₃,h₄,hd,hu]
    exact le_of_eq (by ring)
  intro h
  have h₄ : 2*(multiplier C c+4)/c ≤ coefficient C c-1 := by
    have he : 1 + 2*(multiplier C c+4)/c ≤ coefficient C c := le_max_right _ _
    linarith
  rw [div_le_iff₀ hc] at h₄
  have h₅ : (multiplier C c+4)*d ≤ c/2*|(l:ℝ)-i| := by
    linarith only [mul_le_mul_of_nonneg_right h₄ hd',mul_le_mul_of_nonneg_left h hc.le,
      le_mul_of_one_le_right hc.le hd]
  unfold threshold
  linarith only [mul_le_mul_of_nonneg_right h₅ ha.le,mul_le_mul_of_nonneg_right h₁ ha.le,
    mul_nonneg hu' ha.le]

private theorem charge_of_rows (hc : 0 < c) (hD : 1 ≤ D) (hu : 1 ≤ u)
    (ht : (2:ℝ)^j ≤ t) (hw : 0 < w) (hl : Dyad.radius α j / 2 ≤ w)
    (hw' : (w:ℝ) ≤ Dyad.radius α j) (hd : ∀ x, FiniteDepth ω x)
    (he : ∀ i ∈ band 0 (3*D*((t:ℝ)/2^j)),
      ω ∉ overdrawn t C c (amplitude α j) u ((t:ℝ)/2^j) w i) :
    Charge t α j D (coefficient C c) u ω := by
  intro x y hx hy
  let d := (t:ℝ)/2^j
  have hd' : 1 ≤ d := (one_le_div (by positivity)).mpr ht
  have he' : d*Dyad.radius α j = t*angle α j := by
    unfold d Dyad.radius
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have hg : spatialWidth t ≤ d*(2*w) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (show Dyad.radius α j ≤ 2*(w:ℝ) by linarith)
      (zero_le_one.trans hd'))
    rw [he']
    exact mul_le_mul_of_nonneg_left ((angularWidth_antitone
      (by positivity : 0 < (2:ℝ≥0)^j) (by exact_mod_cast ht)).trans (angular_le _ _)) t.coe_nonneg
  have hi := index_bound hD hd' hw hg hx
  let A := threshold C c (amplitude α j) u d (x/w) (y/w)
  have hq : A ≤ Q0 t x y ω := by
    by_contra! h
    apply he _ hi
    apply Set.mem_iUnion.mpr
    obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp hy
    rw [Q0,score0_eq hk.symm] at h
    exact ⟨y/w,x,cell_index hw _,y,cell_index hw _,(offer_score (hd x)).mpr
      ⟨k,hk.le,h⟩⟩
  obtain ⟨h₁,h₂⟩ := threshold_bounds hc hd' hu (amplitude_pos α j) (x/w) (y/w) C
  refine ⟨h₁.trans hq,fun h => ?_⟩
  have hm := cell_separation hw hw' (cell_index hw x) (cell_index hw y)
  have hv : coefficient C c*d ≤ |((y/w:ℤ):ℝ)-((x/w:ℤ):ℝ)|+1 := by
    apply le_of_mul_le_mul_left _ (Dyad.radius_pos α j)
    rw [mul_comm, mul_assoc,he',← mul_assoc]
    exact h.trans hm
  rw [price,← mul_div_assoc,← div_mul_eq_mul_div]
  exact (h₂ hv).trans (add_le_add hq le_rfl)

private theorem sum_rows (hD : 1 ≤ D) (hd : 1 ≤ d) (u : ℝ) :
    ((band 0 (3*D*d)).card:ℝ) * exp (-u-2*d) ≤ 7*D*exp (-u)/d := by
  have hp := zero_lt_one.trans_le hD
  have hq := zero_lt_one.trans_le hd
  have h₀ : ((band 0 (3*D*d)).card:ℝ) ≤ 7*D*d :=
    (card_band _ (by positivity)).trans (by
      linarith only [one_le_mul_of_one_le_of_one_le hD hd])
  apply (mul_le_mul_of_nonneg_right h₀ (exp_pos _).le).trans
  rw [exp_sub,← mul_div_assoc,div_le_div_iff₀ (exp_pos _) hq,two_mul,exp_add]
  have he : d ≤ exp d := by linarith [add_one_le_exp d]
  linarith only [mul_le_mul_of_nonneg_left (mul_self_le_mul_self hq.le he)
    (show 0 ≤ 7*D*exp (-u) by positivity)]

theorem charge_tail (A : Setup α) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ j : ℕ in atTop, ∀ t : ℝ≥0, (2:ℝ)^j ≤ t →
      ∀ D u : ℝ, 1 ≤ D → 1 ≤ u →
        (clocks t).real {ω | ¬Charge t α j D K u ω} ≤ 7*D*exp (-u)/((t:ℝ)/2^j) := by
  obtain ⟨C,c,hC,hc,hh⟩ := duration_decay A
  refine ⟨coefficient C c,coefficient_ge _ _,?_⟩
  filter_upwards [hh] with j h t ht D u hD hu
  let d := (t:ℝ)/2^j
  let n := ⌈(t:ℝ)⌉₊
  have hd : 1 ≤ d := (one_le_div (by positivity)).mpr ht
  have hn : (t:ℝ) ≤ n := Nat.le_ceil _
  have hn' : (n:ℝ) ≤ t+1 := (Nat.ceil_lt_add_one t.coe_nonneg).le
  have hn₀ : duration j ≤ n := by
    rw [← Nat.cast_le (α := ℝ),cast_duration]
    exact ht.trans hn
  obtain ⟨w,hw,hl,hw',h⟩ := h n hn₀
  have h₀ : (n:ℝ) ≤ 2*t := by
    have h₂ : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    linarith
  have h₁ : C*((n:ℝ)/2^j) ≤ 2*C*d := by
    unfold d
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₀ (zero_le_one.trans hC)]
  have h₂ : Decay n w (4/amplitude α j) (2*C*d) c :=
    fun D i l => (h D i l).trans (factor_mono (sub_le_sub_right h₁ _))
  let E := overdrawn t C c (amplitude α j) u d w
  apply le_trans (b := (clocks t).real (⋃ i ∈ band 0 (3*D*d), E i))
  · apply real_mono_ae
    filter_upwards [finite_depth t] with ω hω hh
    by_contra he
    exact hh (charge_of_rows (C := C) (w := w) hc hD hu ht hw hl hw' hω
      (fun i hi h => he (Set.mem_iUnion₂.mpr ⟨i,hi,h⟩)))
  refine (measureReal_biUnion_finset_le _ E).trans ((Finset.sum_le_sum (fun i _ =>
    row_decay (by exact_mod_cast hn) hn' (amplitude_one _ _) hc hd h₂ i u)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact sum_rows hD hd _

end
end KPZ.Centered
