module

public import KPZ.Comparison.Shape.Margins

@[expose] public section

namespace KPZ.Comparison.Shape

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint

variable {q r z x y p v w b α ε η δ D M A H C R K L U E : ℝ} {t h T : ℝ≥0}
  {i j k : ℤ} {ω : Slice} {ρ : Timeline}
  {N l m : ℕ} {n : ℝ≥0} {a d e u : ℝ}
  {S : Set ℝ} {f g : ℝ} {o : ℤ}

structure Between (v η M L E a d s : ℝ) (i o : ℤ) (ρ : Timeline) : Prop where
  size : M*s ≤ d-a ∨ (s = 1 ∧ d-a ≤ M)
  lower : reaches false (ρ (a,d)) i o → ∃ u : ℝ, d-a ≤ u ∧ u ≤ d-a+2*s ∧
    (1-η)*bill v u ((o:ℝ)-i) ≤ passage a d i o ρ + E ∧ |(o:ℝ)-i| ≤ maxSpeed*u+L
  upper : M*s ≤ d-a → ∃ u : ℝ, u ≤ d-a ∧ d-a-2*s ≤ u ∧
    (|(o:ℝ)-i| ≤ v*u → L ≤ u → reaches false (ρ (a,d)) i o ∧
      passage a d i o ρ ≤ (1+η)*bill v u ((o:ℝ)-i) + E)

def priceFactor (q : ℝ) := 1+incline q*(3*maxSpeed+1)+2*speed

theorem Cone.price_one (hq : Cone q) : 1 ≤ priceFactor q := by
  unfold priceFactor
  have hp := hq.incline_nonneg
  have hm := maxSpeed_pos
  linarith only [speed_pos,mul_nonneg hp (by positivity : 0 ≤ 3*maxSpeed+1)]

theorem Between.estimate {s : ℝ} (h : Between v η M L E a d s i o ρ)
    (hq : Cone q) (he : 0 < ε) (hm : Margins q ε v η M)
    (hL : M ≤ L) (hE : L ≤ E) (hs : 0 < s) (ha : a < d) :
    Estimate q ε (duration a d) (2*L) (priceFactor q*E) i o (ρ (a,d)) := by
  have hM := hm.scale
  have hl : 0 < L := by linarith
  have hv := hl.trans_le hE
  have he₁ := le_mul_of_one_le_left hv.le hq.price_one
  have hx : 0 ≤ incline q*(3*maxSpeed+1)*E := by
    have := hq.incline_nonneg
    have := maxSpeed_pos
    positivity
  have hh := sub_pos.mpr ha
  have hhi (hz : |(o:ℝ)-i| ≤ q*(d-a)) (h₁ : 2*L ≤ d-a) :
      reaches false (ρ (a,d)) i o ∧
      passage a d i o ρ ≤ (1+ε)*bill q (d-a) ((o:ℝ)-i) + priceFactor q*E := by
    have hc : M*s ≤ d-a := h.size.resolve_right (fun h₂ => by linarith only [hl,hL,h₁,h₂.2])
    obtain ⟨u,hu,hu',h₃⟩ := h.upper hc
    obtain ⟨h₄,h₅,h₆⟩ := hm.upper hh hs hc hu hu' _ hz
    obtain ⟨hr,hp⟩ := h₃ h₅ (by linarith)
    exact ⟨hr,hp.trans (add_le_add h₆ he₁)⟩
  constructor
  · intro h₀
    rw [span ha.le]
    obtain ⟨u,hu,hu',h₂,h₃⟩ := h.lower h₀
    rcases h.size with hc|⟨hc,hc'⟩
    · exact ((hm.lower hh hs hc hu hu' _).trans h₂).trans (add_le_add le_rfl he₁)
    have hz : |(o:ℝ)-i| ≤ (3*maxSpeed+1)*E := by
      have hu'' : u ≤ 3*E := by linarith
      linarith only [h₃,hE,mul_le_mul_of_nonneg_left hu'' maxSpeed_pos.le]
    have hb := (hq.bill_upper hh _).trans (mul_le_mul_of_nonneg_left hz hq.incline_nonneg)
    have h₄ := (mul_nonneg (sub_nonneg.mpr hm.small)
      (hm.larger.bill_nonneg (hh.le.trans hu) ((o:ℝ)-i))).trans h₂
    apply (mul_le_of_le_one_left (hq.bill_nonneg hh.le _) (sub_le_self _ he.le)).trans
    change _ ≤ passage a d i o ρ + priceFactor q*E
    unfold priceFactor
    linarith only [hb,h₄,mul_pos speed_pos hv]
  · intro hz
    rw [span ha.le] at hz ⊢
    rcases le_or_gt (2*L) (d-a) with h₀|h₀
    · exact (hhi hz h₀).2
    change passage a d i o ρ ≤ _
    apply (passage_le ha.le i o ρ).trans
    unfold priceFactor
    linarith only [hx,mul_le_mul_of_nonneg_left (show d-a ≤ 2*E by linarith) speed_pos.le,
      hv,mul_nonneg (show 0 ≤ 1+ε by positivity) (hq.bill_nonneg hh.le ((o:ℝ)-i))]
  · intro hz h₀
    rw [span ha.le] at hz h₀
    exact (hhi hz h₀).1

end
end KPZ.Comparison.Shape
