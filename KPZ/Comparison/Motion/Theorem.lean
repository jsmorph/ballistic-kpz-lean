module

public import KPZ.Comparison.Motion.Price

@[expose] public section

namespace KPZ.Comparison.Motion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}
  {V : Set ℝ} {s₀ t₀ Δ : ℝ} {X Y : ℤ}
  {κ : ℝ≥0} {m : ℕ}

def Moving (A D G : ℝ) (S : Set ℝ) (n : ℝ≥0) (r : ℝ) (ρ : Timeline) :=
  ∀ {a d e f : ℝ} {i o j k : ℤ} {Δ : ℝ}, Problem S n A a d i o ρ →
    Portion S a d e f i o j k Δ ρ → Allowance n (spanScale e f) r Δ →
      |(k:ℝ)-j| ≤ D*bracket n (spanScale e f) r^G*spatialWidth (spanScale e f) ∧
      |passage e f j k ρ| ≤ D*bracket n (spanScale e f) r^G*beta (spanScale e f)

theorem Moving.restrict (h : Moving A D G V n r ρ) (hS : S ⊆ V) : Moving A D G S n r ρ :=
  by
    intro a d e f i o j k Δ hp hx
    exact h (hp.mono hS) (hx.mono hS)

theorem Moving.cost (h : Moving A D G S n r ρ) (hp : Problem S n A a d i o ρ)
    (hx : Portion S a d e f i o j k Δ ρ) (hΔ : Allowance n (spanScale e f) r Δ)
    (hy : passage e f j k ρ ≤ y)
    (hy' : passage a e i j ρ + y + passage f d k o ρ ≤ passage a d i o ρ + Δ)
    (hc : Coherent S ρ) (hr : 1 ≤ r) (hG : 1 ≤ G) :
    |y| ≤ (D+1)*bracket n (spanScale e f) r^G*beta (spanScale e f) := by
  have h₀ := abs_le.mp (h hp hx hΔ).2
  have h₁ := hx.total hc hp.start hp.finish
  have h₂ := hΔ.fee hr hG
  unfold costScale at h₂
  have hb := zero_le_one.trans (hr.trans (bracket_ge n (spanScale e f) r))
  have hg := mul_nonneg (rpow_nonneg hb G) (beta_pos (spanScale e f)).le
  rw [abs_le]
  constructor <;> linarith only [h₀,h₁,h₂,hy,hy',hg]

theorem moving (hh : Endpoint.Hypotheses) (hs : Step q B κ ε) (hq' : 1/2 ≤ q)
    (hw : ∀ᶠ t : ℝ≥0 in atTop, B*angularWidth (κ*t) ≤ angularWidth t)
    (hA : 1 ≤ A) (hC : 1 ≤ C) (hp : 1 ≤ p) :
    ∃ D G : ℝ, C ≤ D ∧ p ≤ G ∧ ∀ {S : Set ℝ} {n : ℝ≥0} {r : ℝ} {ρ : Timeline},
      Stable S κ → Region q ε A C p H S n r ρ → Moving A D G S n r ρ := by
  obtain ⟨D,G,hD,hG,hd⟩ := displacement (H := H) hh hs hw hA hC hp
  have hg := zero_le_one.trans (hp.trans hG)
  obtain ⟨E,P,hE,_,he⟩ := price (A := A) (H := H) hh hs.cone hq'
    (by linarith only [hs.small]) hC hp hD hg
  refine ⟨max D E,max G P,hE.trans (le_max_right _ _),hG.trans (le_max_left _ _),?_⟩
  intro S n r ρ hS h a d e f i o j k Δ hv hx hΔ
  have h₀ := hd hS h hv hx hΔ
  have h₁ := he h (hx.slab hv) (Or.inl (hx.sites hv h.coherent h.localized hΔ.total).1) h₀
  have hr := h.tail.trans (bracket_ge n (spanScale e f) r)
  rw [costScale,← mul_assoc] at h₁
  exact ⟨h₀.trans (mul_le_mul_of_nonneg_right (power_mono hr (zero_le_one.trans hD)
    (le_max_left _ _) (le_max_left _ _)) (spatialWidth_pos (spanScale_pos _ _)).le),
    h₁.trans (mul_le_mul_of_nonneg_right (power_mono hr (zero_le_one.trans (hC.trans hE))
    (le_max_right _ _) (le_max_right _ _)) (beta_pos _).le)⟩

theorem motion (h : Endpoint.Hypotheses) (hA : 1 ≤ A) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ S : Set ℝ, S.Countable → ∀ n : ℝ≥0, 1 ≤ n →
      ∀ r : ℝ, 1 ≤ r → Except process (C*exp (-r)) (Moving A C p S n r) := by
  have hq : Cone (1/2) := ⟨by norm_num,by norm_num⟩
  obtain ⟨B,ε,κ,hs,hw⟩ := choose_step h.angle h.loss hq
  obtain ⟨C,p,H,hC,hp,_,hh⟩ := region h hq le_rfl hs.pos (by linarith only [hs.small]) hA
  obtain ⟨D,G,hD,hG,hm⟩ := moving (H := H) h hs le_rfl hw hA hC hp
  refine ⟨D,G,hC.trans hD,hp.trans hG,?_⟩
  intro S hS n hn r hr
  obtain ⟨V,hV,h₀,h₁⟩ := stable hS κ
  apply ((hh V hV n hn r hr).mono (mul_le_mul_of_nonneg_right hD (exp_pos _).le)).imp
  exact fun _ hv => Moving.restrict (hm h₁ hv) h₀

end
end KPZ.Comparison.Motion
