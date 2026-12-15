module

public import KPZ.Comparison.Shape.Frame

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

theorem Cone.enlarge (hq : Cone q) (hv : Cone v) (h : q ≤ v) (ha : 0 < a) (z : ℝ) :
    bill q a z ≤ bill v a z := by
  obtain ⟨p,hp,hh⟩ := hq.bill_line ha z
  rw [hh]
  exact hv.bill_support (hp.trans (hq.incline_mono hv h)) ha z

theorem enlarge_eq (h : q ≤ v) (ha : 0 < a)
    (hz : |z| ≤ q*a) : bill v a z = bill q a z := by
  have hu : |z/a| ≤ q := by rwa [abs_div,abs_of_pos ha,div_le_iff₀ ha]
  rw [bill_inside hu,bill_inside (hu.trans h)]

structure Margins (q ε v η M : ℝ) : Prop where
  larger : Cone v
  tol : 0 < η
  small : η ≤ 1
  scale : 4 ≤ M
  lower : ∀ {a d u : ℝ}, 0 < a → 0 < u → M*u ≤ a → a ≤ d → d ≤ a+2*u →
    ∀ z, (1-ε)*bill q a z ≤ (1-η)*bill v d z
  upper : ∀ {a d u : ℝ}, 0 < a → 0 < u → M*u ≤ a → d ≤ a → a-2*u ≤ d →
    ∀ z, |z| ≤ q*a → a ≤ 2*d ∧ |z| ≤ v*d ∧ (1+η)*bill v d z ≤ (1+ε)*bill q a z

theorem margins (hw : WindowTail) (hq : Cone q) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ v η M, Margins q ε v η M := by
  let v := (1+q)/2
  let η := ε/4
  have hp := hq.pos
  have hq' := hq.lt
  have hv : Cone v := ⟨by unfold v; linarith,by unfold v; linarith⟩
  have hl : q < v := by unfold v; linarith
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1 := by unfold η; linarith
  obtain ⟨δ,hδ,hδ',h⟩ := hv.variation hw hη
  let r := min δ (v-q)
  have hr : 0 < r := lt_min hδ (sub_pos.mpr hl)
  have hr' : r ≤ δ := min_le_left _ _
  have h₀ : q*(1+r) ≤ v := by
    linarith only [mul_le_of_le_one_left hr.le hq'.le,show r ≤ v-q from min_le_right _ _]
  let M := 4+4/r
  have hm : 4 ≤ M := le_add_of_nonneg_right (by positivity)
  have h₁ {a u : ℝ} (hu : 0 < u) (h₁ : M*u ≤ a) : 4*u ≤ r*a := by
    have h₂ : r*M = 4*r+4 := by unfold M; field_simp
    have h₃ := mul_le_mul_of_nonneg_left h₁ hr.le
    rw [← mul_assoc,h₂] at h₃
    linarith only [h₃,mul_pos hr hu]
  refine ⟨v,η,M,hv,hη,hη',hm,?_,?_⟩
  · intro a d u ha hu hs hd hd' z
    have h₂ : d ≤ (1+δ)*a :=
      by linarith only [h₁ hu hs,hd',hu,mul_le_mul_of_nonneg_right hr' ha.le]
    have h₃ := (hq.enlarge hv hl.le ha z).trans (h a d ha hd h₂ z)
    have h₄ : (1-ε)*(1+η) ≤ 1-η := by
      unfold η
      nlinarith
    exact (mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr he')).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₄ (hv.bill_nonneg (ha.le.trans hd) z))
  · intro a d u ha hu hs hd hd' z hz
    have h₂ : a ≤ 2*d := by linarith only [hd',hs,mul_le_mul_of_nonneg_right hm hu.le]
    have h₃ : 0 < d := by linarith
    have h₄ : a ≤ (1+r)*d :=
      by linarith only [hd',h₁ hu hs,mul_le_mul_of_nonneg_left h₂ hr.le]
    have h₅ : a ≤ (1+δ)*d := h₄.trans (by gcongr)
    have h₆ := (mul_le_mul_of_nonneg_left h₄ hp.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₀ h₃.le : q*((1+r)*d) ≤ v*d)
    have h₇ : (1+η)*(1+η) ≤ 1+ε := by unfold η; nlinarith
    refine ⟨h₂,hz.trans h₆,?_⟩
    apply (mul_le_mul_of_nonneg_left (h d a h₃ hd h₅ z) (by positivity : 0 ≤ 1+η)).trans
    rw [← mul_assoc,enlarge_eq hl.le ha hz]
    exact mul_le_mul_of_nonneg_right h₇ (hq.bill_nonneg ha.le z)

end
end KPZ.Comparison.Shape
