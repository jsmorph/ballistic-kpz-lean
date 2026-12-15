module

public import KPZ.Bracket.Location

@[expose] public section

namespace KPZ.Bracket

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ ρ ν : LineLaw} {Q : FieldLaw} {τ : Time} {F : Passage} {f g : Line}
  {w : Pair} {a b c d x y z v p q r s t u ε δ B C D E K L R : ℝ}

open Drift.Parabola

structure Scale (τ : Time) (r D E : ℝ) : Prop where
  size : 1 ≤ r
  slope : 1 ≤ D
  error : 0 ≤ E
  gap : 2*r + 4*τ.val*r^2 + 4*E ≤ τ.val*D/8

theorem scales (hn : Normalized σ Q) (ha : 0 < a) (hb : a ≤ b) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ r : ℝ, 1 ≤ r →
      ∀ τ : Time, τ.val ∈ Icc a b →
        ∃ E : ℝ, Scale τ r (C*r^p) E ∧ ∀ y : ℝ,
          Except (σ.prod Q : Measure Pair) (C/2*exp (-r)) (Control τ E y) := by
  obtain ⟨K,s,hK,h⟩ := controls hn
  have hb' := ha.trans_le hb
  let C := max 1 (max (2*K) ((2+4*b+4*K*(b+1))*8/a))
  let p := max 2 s
  have hC : 1 ≤ C := le_max_left _ _
  have hK' : 2*K ≤ C := le_max_of_le_right (le_max_left _ _)
  have he : 2+4*b+4*K*(b+1) ≤ a*C/8 := by
    have hi : (2+4*b+4*K*(b+1))*8/a ≤ C := le_max_of_le_right (le_max_right _ _)
    linarith only [(div_le_iff₀ ha).mp hi]
  have hp : 1 ≤ p := le_max_of_le_left one_le_two
  refine ⟨C,p,hC,hp,fun r hr τ ht => ⟨K*canonicalHeight τ*r^s,?_,?_⟩⟩
  · have hv := canonicalHeight_pos τ
    have hv' : canonicalHeight τ ≤ b+1 := by
      rcases le_total (canonicalHeight τ) 1 with h₁|h₁
      · linarith
      have hx := le_self_pow₀ h₁ (by decide : 3 ≠ 0)
      rw [canonicalHeight_cube] at hx
      linarith [ht.2]
    have hr' := zero_lt_one.trans_le hr
    have hc := zero_lt_one.trans_le hC
    have h₂ : r^2 ≤ r^p := by
      rw [← Real.rpow_two]
      exact rpow_le_rpow_of_exponent_le hr (le_max_left _ _)
    have h₁ := (le_self_pow₀ hr (by decide : 2 ≠ 0)).trans h₂
    refine ⟨hr,one_le_mul_of_one_le_of_one_le hC (hr.trans h₁),by positivity,?_⟩
    have h₃ := mul_le_mul ht.2 h₂ (sq_nonneg _) hb'.le
    have h₄ := mul_le_mul (mul_le_mul_of_nonneg_left hv' hK.le)
      (rpow_le_rpow_of_exponent_le hr (show s ≤ p from le_max_right _ _))
      (by positivity) (by positivity)
    have h₅ := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ r^p)
    have h₆ := mul_le_mul_of_nonneg_right ht.1 (show 0 ≤ C*r^p by positivity)
    linarith only [h₁,h₃,h₄,h₅,h₆]
  · exact fun y => (h τ y r hr).mono
      (mul_le_mul_of_nonneg_right (by linarith only [hK']) (exp_pos _).le)

def cutoff (τ : Time) (r E : ℝ) := r+4*τ.val*r^2+2*E

theorem Scale.radius (h : Scale τ r D E) : r ≤ cutoff τ r E := by
  have ht : 0 < τ.val := τ.property
  unfold cutoff
  linarith only [h.error,show 0 ≤ 4*τ.val*r^2 by positivity]

theorem Scale.low (h : Scale τ r D E) (hc : Control τ E r w)
    (hp : |p| ≤ r) (hy : y ≤ r) :
    Left τ (w.1+linearDrift p) w.2 y (cutoff τ r E) := by
  have hl := hc.2.1.linear p
  obtain ⟨x,hx⟩ := (hl.maximizes r).1
  refine Left.mono (z := r) ⟨x,?_,hx⟩ hc.1 hl hy
  unfold cutoff
  linarith only [hc.close h.size hp hx]

theorem Scale.high (h : Scale τ r D E) (hc : Control τ E (-r) w) (hy : -r ≤ y) :
    Right τ (w.1+linearDrift D) w.2 y (cutoff τ r E) := by
  have hl := hc.2.1.linear D
  obtain ⟨x,hx⟩ := (hl.maximizes (-r)).1
  refine Right.mono (y := -r) ⟨x,?_,hx⟩ hc.1 hl hy
  unfold cutoff
  linarith only [hc.far_right h.slope h.error hx,h.gap]

theorem Scale.negative (h : Scale τ r D E) (hc : Control τ E r w) (hy : y ≤ r) :
    Left τ (w.1+linearDrift (-D)) w.2 y (-cutoff τ r E) := by
  have hl := hc.2.1.linear (-D)
  obtain ⟨x,hx⟩ := (hl.maximizes r).1
  refine Left.mono (z := r) ⟨x,?_,hx⟩ hc.1 hl hy
  unfold cutoff
  linarith only [hc.far_left h.slope h.error hx,h.gap]

end
end KPZ.Bracket
