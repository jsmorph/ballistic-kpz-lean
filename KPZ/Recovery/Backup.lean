module

public import KPZ.Realize.Fallback

@[expose] public section

namespace KPZ.Recovery

open MeasureTheory Set Filter Topology Penalty Road Local Junction Hull
open scoped Classical
noncomputable section

variable {U : Ultrafilter ℕ} {C : ℕ → Setup} {J P T : ℕ}
  {κ K D h L ε η u : ℝ} {c : Setup} {ω : Inputs}

open Tests Realize

variable {j : ℤ} {ν ξ δ : ℝ} {w : List Point}

def backupCost (P : ℕ) := (6*joinBound P)^2 * lightMoment P

theorem backup_pos (P : ℕ) : 0 < backupCost P := by
  have hb := joinBound_pos P
  have := lightMoment_pos P
  unfold backupCost
  positivity

theorem backup_second (c : Setup) (P : ℕ) (ht : 0 < T) (hw : Plan J 0 (finish T j) w) :
    (∫ ω, c.chargeList P w ω^2 ∂inputs c.Λ) ≤ backupCost P*T^2 := by
  have hb := joinBound_pos P
  have hm := lightMoment_pos P
  have hx : (1:ℝ) ≤ T := by exact_mod_cast ht
  apply (charge_moment c P hw (by decide : 0 < 2) (by decide)).trans
  simp only [finish,Prod.fst_zero,sub_zero,Int.toNat_natCast]
  have hu : 2*joinBound P*(2*T+1) ≤ 6*joinBound P*T := by
    linarith only [mul_le_mul_of_nonneg_left hx hb.le]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 2) hm.le).trans_eq
    (by unfold backupCost; ring)

def pay (c : Setup) (P T : ℕ) (w : List Point) (a L : ℝ) (E : Set Inputs) (ω : Inputs) :=
  a*T + E.indicator (fun _ => L*T) ω + c.chargeList P w ω^2/(L*T)

theorem pay_expected {a : ℝ} {E : Set Inputs} (hE : MeasurableSet E)
    (hw : Plan J 0 (finish T j) w) (ht : 0 < T) (hL : 0 < L)
    (hδ : backupCost P ≤ δ*L) (hp : (inputs c.Λ).real E ≤ δ/L) :
    Regular c.Λ (pay c P T w a L E) ∧
      (∫ ω, pay c P T w a L E ω ∂inputs c.Λ) ≤ (a+2*δ)*T := by
  have hi := (integrable_const (μ := inputs c.Λ) (L*T)).indicator hE
  have hh := (charge_int c P 2 hw).div_const (L*T)
  have hm := (charge_measurable c P hw).pow_const 2
  have ht' : 0 < (T:ℝ) := by positivity
  have ha := integrable_const (μ := inputs c.Λ) (a*T)
  refine ⟨⟨(measurable_const.add (measurable_const.indicator hE)).add
    (hm.div_const _),(ha.add hi).add hh⟩,?_⟩
  unfold pay
  erw [integral_add (ha.add hi) hh,integral_add' ha hi,integral_const,probReal_univ,one_smul,
    integral_indicator hE,setIntegral_const,smul_eq_mul,integral_div]
  have hb : (∫ ω, c.chargeList P w ω^2 ∂inputs c.Λ)/(L*T) ≤ δ*T := by
    rw [div_le_iff₀ (by positivity)]
    apply (backup_second c P ht hw).trans
    linarith only [mul_le_mul_of_nonneg_right hδ (sq_nonneg (T:ℝ))]
  linarith only [hb,mul_le_mul_of_nonneg_right ((le_div_iff₀ hL).mp hp) ht'.le]

theorem pay_covers {a : ℝ} {E : Set Inputs} (ht : 0 < T) (ha : 0 ≤ a) (hL : 0 < L)
    {x : ℝ} (h₁ : x ≤ c.chargeList P w ω) (h₂ : ω ∉ E → x ≤ a*T) :
    x ≤ pay c P T w a L E ω := by
  unfold pay
  by_cases he : ω ∈ E
  · rw [indicator_of_mem he]
    have h : c.chargeList P w ω ≤ L*T+c.chargeList P w ω^2/(L*T) := by
      rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
      linarith only [sq_nonneg (c.chargeList P w ω-L*T),sq_nonneg (c.chargeList P w ω),
        sq_nonneg (L*T)]
    linarith only [h,h₁,mul_nonneg ha (Nat.cast_nonneg (α := ℝ) T)]
  rw [indicator_of_notMem he,add_zero]
  exact (h₂ he).trans (le_add_of_nonneg_right (by positivity))

end
end KPZ.Recovery
