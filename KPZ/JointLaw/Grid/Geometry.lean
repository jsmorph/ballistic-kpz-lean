module

public import KPZ.JointLaw.Grid.Center

@[expose] public section

namespace KPZ.JointLaw.Branch

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Drift

variable {σ : LineLaw} {z s t u v a b r d p q : ℝ} {m n : ℕ}

open KPZDirectedLandscape Intrinsic Geodesics Comparison.Endpoint

variable {x y h c D B Δ : ℝ} {f g F H K U V : Line}

variable {G : ℝ → ℝ}

def Sandwiched (u B : ℝ) (U V : Line) (G : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, |x| ≤ u+2 → |y| ≤ u+2 → x ≤ y →
    V y - V x - B*(y-x) ≤ G y - G x ∧ G y - G x ≤ U y - U x + B*(y-x)

theorem near_departure {J : Line} (hv : |v| ≤ u) (hm : ∀ x : ℝ, |x-v| ≤ 1 →
      H x + G x ≤ H v + G v + u*h)
    (hw : v ∈ Icc (z-Δ) z) (hΔ : Δ ≤ 1/2) (ht : t ≤ 1/2)
    (hd : |p|+B ≤ d) (hd' : 0 ≤ d) (ha : u*h+2*b+d*Δ ≤ a)
    (hG : Sandwiched u B U V G) (hr : regular p z Δ b a d t (H,J) U V) :
    J (z-Δ) - H (z-Δ) = J z - H z := by
  have hz : |z| ≤ u+2 := by
    rw [abs_le]
    constructor <;> linarith [hw.1,hw.2,(abs_le.mp hv).1,(abs_le.mp hv).2]
  have h₁ := (hG _ _ (hv.trans (by linarith)) hz hw.2).1
  have h₂ := (abs_le.mp (hr.1 v hw)).2
  simp only [ContinuousMap.sub_apply,linearDrift_apply] at h₂
  have h₃ := (abs_le.mp (hr.2.1 v hw)).2
  have h₄ := mul_le_mul_of_nonneg_right (show -p+B ≤ d by linarith [neg_le_abs p]) (sub_nonneg.mpr hw.2)
  have h₅ := mul_le_mul_of_nonneg_left (show z-v ≤ Δ by linarith [hw.1]) hd'
  have he : ∀ x : ℝ, |x-v| ≤ 1 → H x + G x ≤ H z + G z + a := by
    intro x hx
    linarith only [hm x hx,h₁,h₂,h₃,h₄,h₅,ha]
  apply hr.2.2
  · intro s hs
    have hx : |z-s-v| ≤ 1 := abs_le.mpr (by
      constructor <;> linarith [hs.1,hs.2,hw.1,hw.2])
    have hh : |z-s| ≤ u+2 := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hv).1,(abs_le.mp hv).2,(abs_le.mp hx).1,(abs_le.mp hx).2]
    have hl := (hG (z-s) z hh hz (by linarith [hs.1])).2
    simp only [ContinuousMap.sub_apply,linearDrift_apply]
    have hk := mul_le_mul_of_nonneg_right
      (show p+B ≤ d by linarith [le_abs_self p]) hs.1
    linarith only [he _ hx,hl,hk]
  intro s hs
  have hx : |z+s-v| ≤ 1 := abs_le.mpr (by
    constructor <;> linarith [hs.1,hs.2,hw.1,hw.2])
  have hh : |z+s| ≤ u+2 :=
    by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hv).1,(abs_le.mp hv).2,(abs_le.mp hx).1,(abs_le.mp hx).2]
  have hl := (hG z (z+s) hz hh (by linarith [hs.1])).1
  simp only [Drift.gap,ContinuousMap.sub_apply,linearDrift_apply]
  have hk := mul_le_mul_of_nonneg_right
    (show -p+B ≤ d by linarith [neg_le_abs p]) hs.1
  linarith only [he _ hx,hl,hk]

def centerAt (u h : ℝ) (i : ℕ) := -u + (i:ℝ)*h^2 + 20*u*h^2

theorem centerAt_cover (hu : 1 ≤ u) (hh : 0 < h) (hv : |v| ≤ u) :
    ∃ i ∈ Finset.range (Jump.count u (h^2)), ∀ x : ℝ, |x-v| ≤ 10*u*h^2 →
      x ∈ Icc (centerAt u h i-40*u*h^2) (centerAt u h i) := by
  obtain ⟨i,hi,h₁,h₂⟩ := Jump.grid_cover (pow_pos hh 2) hv
  refine ⟨i,hi,fun x hx => ?_⟩
  unfold centerAt
  have h₃ := mul_le_mul_of_nonneg_right hu (sq_nonneg h)
  constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2,h₁,h₂,h₃,sq_nonneg h]

theorem grid_agreement {J : Line}
    (hu : 1 ≤ u) (hh : 0 < h) (hΔ : 40*u*h^2 ≤ 1/2) (ht : t ≤ 1/2)
    (hd : |p|+B ≤ d) (hd' : 0 ≤ d) (ha : u*h+2*b+d*(40*u*h^2) ≤ a)
    (hG : Sandwiched u B U V G) (hm : Monotone fun x => K x-H x)
    (hi : ∀ x y : ℝ, |x| ≤ u+2 → |y| ≤ u+2 → x ≤ y → K y - K x ≤ J y - J x)
    (hr : ∀ i ∈ Finset.range (Jump.count u (h^2)),
      regular p (centerAt u h i) (40*u*h^2) b a d t (H,J) U V)
    (hv : |v| ≤ u) (hmax : ∀ x : ℝ, |x-v| ≤ 1 → H x + G x ≤ H v + G v + u*h)
    {x₁ x₂ : ℝ} (hx₁ : |x₁-v| ≤ 10*u*h^2) (hx₂ : |x₂-v| ≤ 10*u*h^2) :
    K x₁-H x₁ = K x₂-H x₂ := by
  obtain ⟨i,hi',hc⟩ := centerAt_cover hu hh hv
  let z := centerAt u h i
  let Δ := 40*u*h^2
  have hΔ' : Δ ≤ 1/2 := hΔ
  have hv' : v ∈ Icc (z-Δ) z := hc v (by rw [sub_self,abs_zero];positivity)
  have he := near_departure hv hmax hv' hΔ' ht hd hd' ha hG (hr i hi')
  have h₁ : |z-Δ| ≤ u+2 := by
    rw [abs_le]
    constructor <;> linarith [hv'.1,hv'.2,(abs_le.mp hv).1,(abs_le.mp hv).2]
  have h₂ : |z| ≤ u+2 := by
    rw [abs_le]
    constructor <;> linarith [hv'.1,hv'.2,(abs_le.mp hv).1,(abs_le.mp hv).2]
  have h₃ := hi _ _ h₁ h₂ (hv'.1.trans hv'.2)
  have hl (x : ℝ) (hx : |x-v| ≤ 10*u*h^2) : K x-H x = K z-H z :=
    le_antisymm (hm (hc x hx).2) ((by linarith only [he,h₃] : K z-H z ≤ K (z-Δ)-H (z-Δ)).trans
      (hm (hc x hx).1))
  exact (hl _ hx₁).trans (hl _ hx₂).symm

end
end KPZ.JointLaw.Branch
