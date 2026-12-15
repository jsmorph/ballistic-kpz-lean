module

public import KPZ.Comparison.Motion.Support

@[expose] public section

namespace KPZ.Comparison.Motion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}

theorem Separated.bill_gap (h : Separated q A) (hq : Cone q) (ha : 0 < a)
    (hd : a < d) (hx : A*|x/d| ≤ q) (hz : A*|x/d| ≤ |z/a|) :
    bill q d x + bill q a z/2 ≤ bill q a z + bill q (d-a) (x-z) := by
  have hd' := ha.trans hd
  obtain ⟨p,hp,he,h⟩ := h _ hx
  have h₁ := mul_le_mul_of_nonneg_left (h _ hz) ha.le
  have h₂ := hq.bill_support hp (sub_pos.mpr hd) (x-z)
  have h₃ : bill q d x = (speed-dual p)*d+p*x := by
    rw [Shape.bill,he,mul_add,mul_left_comm d p,mul_div_cancel₀ _ hd'.ne',mul_comm d]
  rw [mul_left_comm a (2*p),mul_div_cancel₀ _ ha.ne'] at h₁
  change _ ≤ bill q a z at h₁
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right (speed_le_dual p) ha.le]

structure Step (q A K ε : ℝ) : Prop where
  cone : Cone q
  factor : 2 ≤ A
  ratio : 2 ≤ K
  separation : Separated q A
  pos : 0 < ε
  small : ε ≤ 1/4
  loss : 2*ε*K ≤ 1/8

theorem Step.gap (h : Step q A K ε) (ha : 0 < a) (hd : d = K*a)
    (hx : A*|x/d| ≤ q) (hz : A*|x/d| ≤ |z/a|) :
    (1+ε)*bill q d x + bill q a z/4 ≤ (1-ε)*(bill q a z + bill q (d-a) (x-z)) := by
  have hk := h.ratio
  have he := h.pos
  have he' := h.small
  have hA := h.factor
  have hl : a < d := by linarith only [hd,ha,mul_le_mul_of_nonneg_right hk ha.le]
  have hf := h.separation.bill_gap h.cone ha hl hx hz
  have hb := h.cone.bill_nonneg ha.le z
  have h₁ := (le_mul_of_one_le_left (abs_nonneg _) (by linarith : 1 ≤ A)).trans hz
  have h₂ : bill q d x ≤ K*bill q a z := by
    apply (mul_le_mul_of_nonneg_left (h.cone.monotone h₁) (ha.trans hl).le).trans_eq
    rw [Shape.bill,← mul_assoc,hd]
  linarith only [mul_le_mul_of_nonneg_left hf (by linarith : 0 ≤ 1-ε),
    mul_le_mul_of_nonneg_left h₂ he.le,mul_le_mul_of_nonneg_right h.loss hb,
    mul_le_mul_of_nonneg_right he' hb]

theorem choose_step (ha : AngularContraction) (hl : SuperlinearLoss) (hq : Cone q) :
    ∃ A ε : ℝ, ∃ K : ℝ≥0, Step q A K ε ∧
      ∀ᶠ t : ℝ≥0 in atTop, A*angularWidth (K*t) ≤ angularWidth t := by
  obtain ⟨A,hA,h⟩ := separate hl hq
  obtain ⟨r,hr,hr',hg⟩ := ha.geometric
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul (2*A)
  rw [mul_zero] at he
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨k,hk,hk'⟩ := ((ht.eventually_ge_atTop 2).and
    (he.eventually (gt_mem_nhds zero_lt_one))).exists
  let K : ℝ≥0 := 2^k
  have hK : 2 ≤ (K:ℝ) := by simpa [K] using hk
  have hK' : 0 < (K:ℝ) := by linarith
  let ε : ℝ := 1/(16*K)
  have hε : 0 < ε := by unfold ε; positivity
  have hs : ε ≤ 1/4 := by unfold ε; rw [div_le_iff₀ (by positivity)]; linarith
  have hs' : 2*ε*K ≤ 1/8 := by unfold ε; field_simp; norm_num
  refine ⟨A,ε,K,⟨hq,hA,hK,h,hε,hs,hs'⟩,?_⟩
  filter_upwards [hg,eventually_gt_atTop 0] with t hg ht
  have hh := mul_le_mul_of_nonneg_left (hg k).1 (by linarith : 0 ≤ A)
  change A*angularWidth (dyadic t k) ≤ angularWidth t
  linarith only [hh,mul_le_mul_of_nonneg_right hk'.le (angularWidth_pos ht).le]

end
end KPZ.Comparison.Motion
