module

public import KPZ.RoadLower.Packing

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open Penalty Road Barrier ProbabilityTheory
open scoped Witness Classical

variable {Λ k m n r R M i j t : ℕ} {f : Frame} {ω : Inputs}
  {ρ W E a b C p s u α κ δ L : ℝ}

theorem fine_penalty (t : ℕ) :
    ∀ᶠ i : ℕ in atTop, Fine (i+t) (penalty i) := by
  obtain ⟨C,_,h⟩ := Penalty.shape_comparison (by norm_num : (0:ℝ) < 1)
  have he := (Separation.diagonal_error (by norm_num : (0:ℝ) < 1/4)
    (by norm_num : 1 < (2:ℕ)^100) (by norm_num)).const_mul C
  rw [mul_zero] at he
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  filter_upwards [eventually_ge_atTop t,penalty_limit.eventually h,
    he.eventually_le_const zero_lt_one,hp.eventually_le_const speed_pos] with i hi h he hp
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at he
  change C*√(meshError (penalty i)) ≤ _ at he
  have hs := (h 0 (by norm_num)).trans he
  rw [profile_zero,abs_sub_comm] at hs
  constructor
  · rw [penalty,Dyad.duration,← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · unfold Penalty.v
    linarith only [(abs_le.mp hs).2,hp]
  apply (mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ 2^(i+t))).trans
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one,
    show (4:ℝ) = 2*2 by norm_num,mul_pow,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem penalty_room (a : ℝ) :
    ∀ᶠ i : ℕ in atTop, ∀ n : ℕ, (n:ℝ) ≤ ((2:ℝ)^i)^10 →
      6500*(n:ℝ)^2 ≤ penalty i ∧ 2*a*n ≤ penalty i := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [ht.eventually_ge_atTop 6500,ht.eventually_ge_atTop (2*a)] with i hi hi' n hn
  have hp : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
  have he : (penalty i:ℝ) = ((2:ℝ)^i)^100 := by
    rw [penalty,Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_mul,mul_comm]; norm_num
  rw [he]
  constructor
  · apply (mul_le_mul hi (pow_le_pow_left₀ (by positivity) hn 2) (by positivity) (by positivity)).trans
    rw [← pow_mul,← pow_succ']
    exact pow_le_pow_right₀ hp (by decide)
  apply (mul_le_mul hi' hn (by positivity) (by positivity)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ hp (by decide)

def GroupBound (α D c : ℝ) (i t : ℕ) :=
  ∀ s : ℝ, ∀ M : ℕ, Parameters s M → ∀ n : ℕ, ∀ u q : ℝ, Admissible M n u →
    1000/s ≤ n*u → (n:ℝ) ≤ ((2:ℝ)^i)^10 →
    D*2^(i+t)*angle α i ≤ n*u → u ≤ angle α (i+t) →
    0 < q → q ≤ Contact.price α (i+t) →
    Road.price (penalty i) s n u ≤ q*n →
    c*amplitude α i*√(angle α i/u) ≤ q*n

theorem group_bound (A : Setup α) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      ∀ m : ℕ, ∃ (t : ℕ) (D c : ℝ), 1 ≤ D ∧ 0 < c ∧
        ∀ᶠ i : ℕ in atTop, Touch α i → angle α (i+m) ≤ γ*angle α i →
          GroupBound α D c i t := by
  obtain ⟨L,κ,δ,hL,hκ,hκ',hδ,ha⟩ := arch_panels A
  obtain ⟨b,hb,hm⟩ := panel_estimate A
  have hb' := zero_lt_one.trans_le hb
  let γ := κ/(4*b)
  have hγ : γ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨γ,by unfold γ; positivity,hγ,?_⟩
  intro m
  obtain ⟨t,ht,hd,⟨p,hp,hp'⟩⟩ :=
    ((eventually_ge_atTop m).and ((A.price_small (by positivity : 0 < δ/(2*b))).and ha)).exists
  let c := fraction (κ/160) (20*(L+1)) p / 4824 * (δ*2^t)
  have hc := fraction_pos (by positivity : 0 < κ/160) (20*(L+1)) p
  have hs : Tendsto (fun i => i+t) atTop atTop := tendsto_add_atTop_nat t
  refine ⟨t,reserve L,c,by unfold reserve; linarith,by unfold c; positivity,?_⟩
  filter_upwards [hp',hs.eventually hm,fine_penalty t,penalty_room b,
    (radius_large A.alpha A.half).eventually_ge_atTop (4/κ),
    hs.eventually ((price_limit A.half).eventually_le_const zero_lt_one)]
    with i hp' hm hf hn hw hprice hi hi'
  have hα : α ≤ 1 := by linarith [A.half]
  have h₁ : angle α (i+t) ≤ γ*angle α i := (angle_anti hα (by omega)).trans hi'
  have hv := hp' hi _ hf
  have hx : (2:ℝ)^t*Dyad.radius α i = 2^(i+t)*angle α i := by
    rw [Dyad.radius,pow_add]; ring
  have hw' : 4 ≤ κ*2^(i+t)*angle α i := by
    rw [mul_assoc,← hx]
    exact (div_le_iff₀' hκ).mp (hw.trans
      (le_mul_of_one_le_left (Dyad.radius_pos _ _).le (one_le_pow₀ (by norm_num))))
  have he : b*Dyad.radius α (i+t) ≤ κ*2^(i+t)*angle α i/4 := by
    have hh : b*angle α (i+t) ≤ κ*angle α i/4 := by
      rw [show γ = κ/(4*b) from rfl,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h₁
      linarith only [h₁]
    rw [Dyad.radius]
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^(i+t))]
  have hd' : b*amplitude α (i+t) ≤ δ*2^t*amplitude α i/2 := by
    specialize hd i
    rw [Contact.price,Contact.price,pow_add] at hd
    field_simp at hd
    linarith only [hd]
  have H : Basis α (angle α i) (κ*2^(i+t)*angle α i)
      (δ*2^t*amplitude α i) b κ L p (penalty i) (i+t) := by
    refine ⟨angle_pos _ _,hb,hκ,hκ',hL,hp,mul_pos (by positivity) (amplitude_pos _ _),
      rfl,hw',hf,hm,hprice,he,hd',?_⟩
    simpa only [mul_assoc L (2^t),mul_assoc κ (2^t),hx,mul_assoc L (2^(i+t)),
      mul_assoc κ (2^(i+t))] using hv
  intro s M hs n u q hu h₀ hn' h₃ hu' hq hq' hcost
  have hv' := H.price_bound hs hu h₀ (hn n hn').1 (hn n hn').2 h₃
    (hu'.trans (angle_anti hα (by omega))) hu' hq hq' hcost
  unfold c
  rwa [mul_assoc _ (δ*2^t) (amplitude α i)]

end
end KPZ.RoadLower
