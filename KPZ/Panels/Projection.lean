module

public import KPZ.Panels.Alarms
public import KPZ.Panels.Events

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction KPZ.Lattice Hull

def Projects (c : Setup) (J P : ℕ) (κ A f ε : ℝ) (L₀ : ℕ) (ω : Inputs) :=
  ∃ w : Point → ℝ, (∀ x, 0 ≤ w x) ∧
    (∀ s l h, ∀ u : Piece c J P s l h ω, l ≤ h →
      κ*travel c u.a u.b ≤ u.q + f + ∑ i ∈ Finset.Icc l h, w (s,i)) ∧
    ∀ L ≥ L₀, ∀ S, Tour 0 L S →
      ∑ x ∈ S, w x ≤ ε*(L+1) + 3*∑ x ∈ S, high A (bill c P x ω)

variable {J P R M B n : ℕ} {c : Setup} {κ K A ξ q p ε : ℝ}

theorem alarm_scale (J P R B : ℕ) (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, burden κ A R (B*n) *
      ((48*((reach J P R (B*n):ℝ)+1)^2+1)*(1/2)^n) ≤ ξ := by
  let D := burden κ A R B * (48*((reach J P R B:ℝ)+1)^2+1)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 3
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul D
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop 1,ht.eventually (gt_mem_nhds hξ)] with n hn ht'
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (reach J P R (B*n):ℝ)+1 ≤ ((reach J P R B:ℝ)+1)*n := by
    unfold reach
    push_cast
    have hx := mul_le_mul_of_nonneg_left h₁
      (by positivity : (0:ℝ) ≤ 2*(4*J+Lower.pad P+3*R)+1)
    linarith only [hx]
  have h₃ : burden κ A R (B*n) = burden κ A R B * n := by
    unfold burden
    push_cast
    ring
  have h₄ := burden_nonneg R B hκ hA
  have h₅ : (1:ℝ) ≤ (n:ℝ)^2 := one_le_pow₀ h₁
  rw [h₃]
  calc
    _ ≤ burden κ A R B*n *
        ((48*(((reach J P R B:ℝ)+1)*n)^2+(n:ℝ)^2)*(1/2)^n) := by gcongr
    _ = D*((n:ℝ)^3*(1/2)^n) := by unfold D; ring
    _ ≤ _ := ht'.le

theorem alarm_lists (hs : Spacing J P) (hR : Lower.pad P ≤ R)
    (hp : ∀ s i, (inputs c.Λ).real {ω | failsAt c J P R κ K ξ s i ω} ≤ p)
    (hB : 9 ≤ q*B) (hprob : 2^B*p = 1/4)
    (hn : burden κ A R (B*n) * ((48*((reach J P R (B*n):ℝ)+1)^2+1)*(1/2)^n) ≤ ξ)
    (hκ : 0 ≤ κ) (hA : 0 ≤ A) :
    ∀ᵐ ω ∂inputs c.Λ, ∀ᶠ L : ℕ in atTop, ∀ S, Tour 0 L S →
      burden κ A R (B*n) * ∑ x ∈ S, bit (alarm c J P R (B*n) κ K ξ q x ω) ≤ ξ*(L+1) := by
  have hr : 0 < R := by unfold Lower.pad at hR; omega
  have ht : 9*(n:ℝ) ≤ q*(↑(B*n):ℝ) := by
    rw [Nat.cast_mul,← mul_assoc]
    gcongr
  have he : 2^(B*n)*p^n = ((1/2:ℝ)^n)^2 := by
    rw [pow_mul,← mul_pow,hprob,← pow_mul,mul_comm n 2,pow_mul]
    norm_num
  have hu := bit_lists (alarm_measurable _ _ _ _ _ _ _ _ _) (alarm_range c hs hr _ _ _ _ _)
    (alarm_prob hs hR hp ht) (by positivity : (0:ℝ) < (1/2)^n) 0 1
  rw [he,Real.sqrt_sq (by positivity)] at hu
  filter_upwards [hu] with ω hω
  filter_upwards [hω] with L hL
  intro S hS
  have hb := burden_nonneg R (B*n) hκ hA
  have hx := tour_best hS (fun x => bit_nonneg (alarm c J P R (B*n) κ K ξ q x ω))
  apply (mul_le_mul_of_nonneg_left (hx.trans hL) hb).trans
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (L:ℝ)+1)]

theorem projects_of_alarms (hs : Spacing J P) (hR : depth P ≤ R) (hκ : 0 ≤ κ)
    (hξ : 0 ≤ ξ) (hA : 0 ≤ A) (hq : 0 ≤ q) (ht : (4*κ+2*A)*q ≤ ξ)
    (hm : 0 < M) (hc : 2*κ*depth P+A ≤ ξ*R)
    (hb : ∀ s ω, Screen c J P R κ ξ s ω (fun i => failsAt c J P R κ K ξ s i ω))
    {L₀ : ℕ} {ω : Inputs} (ha : ∀ L ≥ L₀, ∀ S, Tour 0 L S →
      burden κ A R M * ∑ x ∈ S, bit (alarm c J P R M κ K ξ q x ω) ≤ ξ*(L+1)) :
    Projects c J P κ A (fee κ A ξ R M) (5*ξ) L₀ ω := by
  let B (s i : ℤ) := failsAt c J P R κ K ξ s i ω
  let w (x : Point) := losses c P R M κ A ξ q x.1 (B x.1) ω x.2
  refine ⟨w,fun x => ?_,fun s l h u hl =>
    project hs hR hκ hξ hA hq ht hm hc (hb s ω) u hl,?_⟩
  · unfold w losses
    exact add_nonneg (add_nonneg (by positivity)
      (mul_nonneg (by norm_num) (high_nonneg hA _)))
      (mul_nonneg (burden_nonneg _ _ hκ hA) (bit_nonneg _))
  · intro L h₀ S hS
    have hL := ha L h₀
    have hx : (S.card:ℝ) ≤ L+1 := by exact_mod_cast hS.card
    have hu : ∑ x ∈ S, w x = S.card*(4*ξ) +
        3*∑ x ∈ S, high A (bill c P x ω) +
        burden κ A R M * ∑ x ∈ S, bit (alarm c J P R M κ K ξ q x ω) := by
      simp only [w,losses,B,alarm,Finset.sum_add_distrib,Finset.sum_const,
        nsmul_eq_mul,Finset.mul_sum]
    rw [hu]
    linarith only [hL S hS,mul_le_mul_of_nonneg_right hx hξ]

theorem projection {U : Ultrafilter ℕ} {C : ℕ → Setup}
    (hs : Spacing J P) (hK : Supports (U:Filter ℕ) C P κ K)
    (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ f : ℝ, 0 ≤ f ∧ ∀ᶠ m in (U:Filter ℕ),
      OnEvents (inputs (C m).Λ) (Projects (C m) J P κ A f ε) := by
  let ξ := ε/5
  let q := ξ / (4*κ+2*A+1)
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hq : 0 < q := by unfold q; positivity
  have ht : (4*κ+2*A)*q ≤ ξ := by
    have he : (4*κ+2*A+1)*q = ξ := mul_div_cancel₀ _ (by positivity)
    linarith only [he,hq]
  obtain ⟨B,hB⟩ := exists_nat_gt (9/q)
  have hB' : 9 ≤ q*(B:ℝ) := by rw [mul_comm]; exact ((div_lt_iff₀ hq).mp hB).le
  have hB₀ : 0 < B := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 9/q) hB)
  let p := (1/4:ℝ) / 2^B
  have hp : 0 < p := by unfold p; positivity
  have hprob : 2^B*p = 1/4 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨R,hsf,hr,hp',hc⟩ :=
    ((Lower.shortfast hs hK (4*J) 2 hξ hp).and ((eventually_ge_atTop (depth P)).and
      ((eventually_ge_atTop (Lower.pad P)).and
        (tendsto_natCast_atTop_atTop.eventually
          (eventually_ge_atTop ((2*κ*depth P+A)/ξ)))))).exists
  have hc' : 2*κ*depth P+A ≤ ξ*R := by
    rw [mul_comm ξ]
    exact (div_le_iff₀ hξ).mp hc
  obtain ⟨n,hn,hn'⟩ := ((alarm_scale J P R B hκ hA hξ).and (eventually_gt_atTop 0)).exists
  refine ⟨fee κ A ξ R (B*n),fee_nonneg _ _ hκ hA hξ.le,?_⟩
  filter_upwards [hsf] with m hm
  have hf (s i : ℤ) : (inputs (C m).Λ).real {ω | failsAt (C m) J P R κ K ξ s i ω} ≤ p :=
    (hm (s,i*R)).1
  have hw (s : ℤ) (ω : Inputs) :
      Screen (C m) J P R κ ξ s ω (fun i => failsAt (C m) J P R κ K ξ s i ω) :=
    fun i => (hm (s,i*R)).2 ω
  have hm' (L : ℕ) : MeasurableSet {ω | ∀ S, Tour 0 L S →
      burden κ A R (B*n) * ∑ x ∈ S, bit (alarm (C m) J P R (B*n) κ K ξ q x ω) ≤ ξ*(L+1)} := by
    apply measurableSet_setOfPred.mpr
    apply Measurable.forall
    intro S
    apply Measurable.forall
    intro _
    exact measurableSet_setOfPred.mp (measurableSet_le
      (measurable_const.mul (Finset.measurable_fun_sum S
        (fun x _ => bit_measurable (alarm_measurable _ _ _ _ _ _ _ _ _ x)))) measurable_const)
  have ha := OnEvents.of_ae hm' (alarm_lists hs hp' hf hB' hprob hn hκ hA)
  apply ha.tail.mono
  intro L ω hω
  have he := projects_of_alarms hs hr hκ hξ.le hA hq.le ht (Nat.mul_pos hB₀ hn') hc' hw hω
  rwa [show 5*ξ = ε by unfold ξ; ring] at he

end
end KPZ.Panels
