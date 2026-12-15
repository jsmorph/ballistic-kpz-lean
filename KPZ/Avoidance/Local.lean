module

public import KPZ.Avoidance.Enlarge

@[expose] public section

namespace KPZ.Avoidance

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Comparison.Shape Intervals Comparison.Endpoint Comparison.Motion

variable {S : Set ℝ} {t m a d e f L q b v s c : ℝ} {ρ : Timeline}
  {i j k x y : ℤ}

structure Bounds (S : Set ℝ) (t m q : ℝ) (ρ : Timeline) : Prop where
  grid : Grid S t
  coherent : Coherent S ρ
  lower : ∀ {a d : ℝ} {x y : ℤ}, a ∈ S → d ∈ S → d ≤ t →
    Route 0 a 0 x ρ → Route a d x y ρ →
    ∀ L : ℝ, m ≤ L → d-a ≤ L → ∀ p : ℝ, |p| ≤ incline q →
      (speed-dual p)*(d-a) + p*((y:ℝ)-x) ≤ passage a d x y ρ + L^(2/3:ℝ)
  upper : ∀ {a d : ℝ} {x y : ℤ}, a ∈ S → d ∈ S → d ≤ t →
    Route 0 a 0 x ρ → reaches false (ρ (0,t)) 0 y → m ≤ d-a → |(y:ℝ)-x| ≤ q*(d-a) →
      reaches false (ρ (a,d)) x y ∧ passage a d x y ρ ≤ bill q (d-a) ((y:ℝ)-x) + (d-a)^(2/3:ℝ)

theorem Bounds.compare (h : Bounds S t m q ρ) (hq : Cone q)
    (hv : Cone v) (hv' : v ≤ q)
    (hg : ∀ p l z : ℝ, |p| ≤ incline v → 0 < l → b*l ≤ |z| →
      (speed-dual p)*l + p*z + c*l ≤ bill q l z)
    (hl : m ≤ d-a) (hp : Portion S 0 t a d 0 i x y 0 ρ)
    (hh : Portion S a d e f x y j k 0 ρ)
    (hx : |(y:ℝ)-x| ≤ v*(d-a)) (hk : b*(f-e) ≤ |(k:ℝ)-j|) :
    c*(f-e) ≤ 4*(d-a)^(2/3:ℝ) := by
  have ht := sub_pos.mpr hp.time
  have hm := sub_pos.mpr hh.time
  have h₁ := hh.before.time
  have h₂ := hh.after.time
  obtain ⟨p,hp₀,hp₁⟩ := hv.bill_line ht ((y:ℝ)-x)
  have hp₂ := hp₀.trans (hv.incline_mono hq hv')
  have hx' := hx.trans (mul_le_mul_of_nonneg_right hv' ht.le)
  have hy := (h.coherent.combine h.grid.zero hp.left hp.right hp.before.time hp.time.le
    hp.before.path hp.path).1
  have hy' := (h.coherent.combine h.grid.zero hp.right h.grid.last
    (hp.before.time.trans hp.time.le) hp.after.time hy (h.coherent.wait hp.right h.grid.last y)).1
  have hu := (h.upper hp.left hp.right hp.after.time hp.before hy' hl hx').2
  rw [bill_inside (by rwa [abs_div,abs_of_pos ht,div_le_iff₀ ht] : |((y:ℝ)-x)/(d-a)| ≤ q),
    ← bill_inside (by rwa [abs_div,abs_of_pos ht,div_le_iff₀ ht] : |((y:ℝ)-x)/(d-a)| ≤ v),
    hp₁] at hu
  have he := (hp.before.append hh.before h.coherent h.grid.zero hp.left hh.left).1
  have he' := (he.append (.strict hh.time hh.path) h.coherent h.grid.zero hh.left hh.right).1
  have hf := h₂.trans hp.after.time
  have hu₁ := h.lower hp.left hh.left (hh.time.le.trans hf) hp.before hh.before (d-a) hl
    (by linarith only [hh.time,h₂]) p hp₂
  have hu₂ := h.lower hh.right hp.right hp.after.time he' hh.after (d-a) hl
    (by linarith only [hh.time,h₁]) p hp₂
  obtain ⟨p',hp',hp''⟩ := hq.bill_line hm ((k:ℝ)-j)
  have hu₃ := h.lower hh.left hh.right hf he (.strict hh.time hh.path) (d-a) hl
    (by linarith only [h₁,h₂]) p' hp'
  rw [← hp''] at hu₃
  linarith only [hu,hu₁,hu₂,hu₃,hg p _ _ hp₀ hm hk,hh.bound]

end
end KPZ.Avoidance
