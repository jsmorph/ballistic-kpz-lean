module

public import KPZ.Exchange.Shift
public import KPZ.Spatial.Cover
public import KPZ.Jump.Scale

@[expose] public section

namespace KPZ.Exchange

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ : LineLaw} {P Q R : FieldLaw} {n m : ℕ} {s t r : Time}
  {p q y x z u δ D : ℝ} {f g : Line} {F G : Passage} {w : Pair}

open Flat (Double)
open TiltLaw (advance more)
variable {h : ℝ} {v : Double}

theorem cap_tail (hp : Normalized σ P) (T : ℝ≥0) (p y : ℝ) (N : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ t : Time, t.val ≤ T →
      Except (σ.prod P : Measure Pair) (1/u^N) (fun w =>
        Capped t y u (addDrift (linearDrift p) w)) := by
  obtain ⟨C,k,hC,_,hb⟩ := hp.bounds ‖p‖₊ T
  have hC' := zero_lt_one.trans_le hC
  let L := max 1 ((T:ℝ)^(2/3:ℝ))
  have hl : 1 ≤ L := le_max_left _ _
  have hl' := zero_lt_one.trans_le hl
  filter_upwards [Jump.parameter k (show 0 < 2*C*L by positivity) N,
    eventually_ge_atTop (2*|y|)] with u hu hy t ht
  obtain ⟨v,hv,hs,he⟩ := hu
  have hv' := zero_lt_one.trans_le hv
  have hd : C*exp (-v) ≤ 1/u^N := by
    refine le_trans ?_ he
    exact mul_le_mul (by nlinarith) (exp_le_exp.mpr (by linarith)) (by positivity)
      (by positivity)
  apply ((hb t ht y v hv).mono hd).imp
  intro w hw
  have h₀ := hw _ (linearDrift_lipschitz (p := p) (A := ‖p‖₊) (by simp)) y
    (by simpa using (canonicalWidth_pos t).le)
  obtain ⟨x,hx⟩ := (h₀.stable.maximizes y).1
  refine ⟨h₀.stable,x,?_,hx⟩
  have hm : canonicalWidth t ≤ L :=
    (rpow_le_rpow t.property.le ht (by norm_num : (0:ℝ) ≤ 2/3)).trans (le_max_right _ _)
  have hf := (h₀.optimizer hx).trans
    (mul_le_mul_of_nonneg_left hm (show 0 ≤ C*v^k by positivity))
  have hh := abs_add_le (x-y) y
  rw [sub_add_cancel] at hh
  linarith only [hf,hh,hy,hs]

private theorem tail_size {v C : ℝ} {N J : ℕ} (hu : 1 ≤ u) (hC : 0 < C)
    (hv : 1 ≤ v) (he : 3*C*exp (-v/2) ≤ 1/u^(N+J)) :
    1*(C*exp (-v))*(2*u^J+1) ≤ 1/u^N := by
  have hu' := zero_lt_one.trans_le hu
  rw [one_mul]
  calc
    _ ≤ C*exp (-v/2)*(3*u^J) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by linarith)) hC.le)
        (by linarith [one_le_pow₀ (n := J) hu]) (by positivity) (by positivity)
    _ = 3*C*exp (-v/2)*u^J := by ring
    _ ≤ 1/u^(N+J)*u^J := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by rw [pow_add]; field_simp

theorem near_tail (hp : Normalized σ P) (p : ℝ) (N m : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ r : Time, r.val = (1/u^m)^3 →
      Except (σ.prod P : Measure Pair) (1/u^N)
        (fun w => Near r u (1/u^m) (addDrift (linearDrift p) w)) := by
  obtain ⟨C,k,hC,_,hb⟩ := hp.bounds ‖p‖₊ 1
  have hC' := zero_lt_one.trans_le hC
  filter_upwards [Jump.parameter k (show 0 < 3*C by positivity) (N+(2*m+1)),
    eventually_ge_atTop 1] with u h₀ hu r hr
  obtain ⟨v,hv,hs,he⟩ := h₀
  have hv' := zero_lt_one.trans_le hv
  have hu' := zero_lt_one.trans_le hu
  have h₁ : canonicalHeight r = 1/u^m := by
    rw [← pow_left_inj₀ (canonicalHeight_pos r).le (by positivity) (by decide : 3 ≠ 0),
      canonicalHeight_cube,hr]
  have h₂ : canonicalWidth r = (1/u^m)^2 := by rw [canonicalWidth_sq,h₁]
  have ht : r.val ≤ ((1 : ℝ≥0) : ℝ) := by
    rw [hr,NNReal.coe_one]
    exact pow_le_one₀ (by positivity) (div_le_self zero_le_one (one_le_pow₀ hu))
  have hw : u ≤ -u + 2*u^(2*m+1)*canonicalWidth r := by
    rw [h₂,pow_succ,mul_comm 2 m,pow_mul]
    field_simp
    linarith
  have hM : 1 ≤ 2*u^(2*m+1) := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hu)
  have hi := Spatial.cover (canonicalWidth_pos r) le_rfl hM (by linarith : -u ≤ u) hw
    (show 0 ≤ C*exp (-v) by positivity) (fun z _ => hb r ht z v hv)
  apply (hi.mono (tail_size hu hC' hv he)).imp
  intro w hw'
  have h (z : ℝ) (hz : |z| ≤ u) :
      Bound canonicalHeight canonicalWidth C k r v (addDrift (linearDrift p) w) z := by
    obtain ⟨x,_,hx,hx'⟩ := hw' z (abs_le.mp hz)
    rw [div_one] at hx
    exact hx' _ (linearDrift_lipschitz (by simp)) z hx
  refine ⟨(h 0 (by simpa using hu'.le)).stable,?_,?_⟩
  · intro z hz
    apply (h z hz).change.trans
    rw [h₁,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ C*v^k by positivity]) (by positivity)
  intro z hz
  obtain ⟨x,hx⟩ := ((h z hz).stable.maximizes z).1
  refine ⟨x,((h z hz).optimizer hx).trans ?_,hx⟩
  rw [h₂]
  exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ C*v^k by positivity]) (by positivity)

end

end KPZ.Exchange
