module

public import KPZ.Response.HorizonRange

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

open Coarse

open Comparison.Motion

variable {g : Descent} {d : ComparisonData} {S : Set ℝ} {y : Input} {D l j : ℕ}
    {c : Center} {N : ℝ≥0} {a b v s u X Z : ℝ} {x i : ℤ} {w p q : List Move}
    {A : Constants d g}

theorem Constants.child (A : Constants d g) (hg : A.Gentle l)
    (hs : s = g.stage l j) (hu : u = g.stage l (j+1))
    (hx : |X| ≤ 2^(j+1+A.J)*spatialWidth (g.stage l (j+1)))
    (hh : g.A*|X/u| ≤ 1/2)
    (h : (1-g.ε)*(bill (1/2) s Z + bill (1/2) (u-s) (X-Z)) ≤
      (1+g.ε)*bill (1/2) u X +
        (1+(surcharge+2)*A.budget l (j+1))*beta (g.stage l (j+1))) :
    |Z| ≤ 2^(j+A.J)*spatialWidth (g.stage l j) := by
  have h₀ : u = g.K*s := by rw [hu,hs,g.stage_succ]
  have h₁ : 0 < s := hs.trans_gt (g.stage_pos l j)
  rcases g.gap h₁ h₀ hh h with h₂|h₂
  · rw [hs,hu] at h₂
    apply (speed_iff (dyad_pos _)).mpr
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_left
      ((speed_iff (dyad_pos _)).mp hx) g.factor.le)
    rw [Nat.succ_add,pow_succ] at h₃
    have h₄ := mul_le_mul_of_nonneg_left (hg j).1 (pow_nonneg zero_le_two (j+A.J))
    linarith only [h₃,h₄,abs_nonneg (Z/(g.stage l j:ℝ))]
  let U := allowance (A.budget l (j+1))
  have hp : 0 < U := allowance_pos (A.budget_pos l (j+1))
  rw [hs,← mul_assoc] at h₂
  have h₃ : bill (1/2) (g.stage l j) Z ≤ g.K*U*beta (g.stage l j) := by
    refine h₂.trans ((mul_le_mul_of_nonneg_left (g.stage_factor l j).1 hp.le).trans_eq ?_)
    ring
  have h₄ := (div_le_iff₀ (beta_pos _)).mpr h₃
  have h₅ := (A.distance _ (dyad_ge (g.index l j)) Z).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₄) (zero_le_one.trans A.radial))
  have h₆ := A.next l (j+1)
  change 2*A.R*(1+g.K*U) ≤ _ at h₆
  rw [Nat.succ_add,pow_succ] at h₆
  exact (div_le_iff₀ (spatialWidth_pos (dyad_pos _))).mp
    (h₅.trans (by linarith only [h₆]))

theorem sibling (g : Descent) (l j : ℕ) :
    1 ≤ (g.stage l (j+1):ℝ)-g.stage l j := by
  rw [g.stage_succ]
  linarith only [mul_le_mul_of_nonneg_right g.big (g.stage_pos l j).le,g.stage_ge l j]

theorem Horizon.descend (h : Horizon d S y D l c N) (hw : Candidate S y l c N x w)
    (he : d.ε = g.ε) (hg : A.Gentle l) (hd : Covers g D N)
    (ht : 2*(g.stage l (j+1):ℝ) ≤ N) (hm : Limited A S y l c N x w (j+1)) :
    Limited A S y l c N x w j := by
  intro a b ha i p hp
  have hk := hd.index ht
  have h₁ : 1 ≤ b-a := (g.stage_ge l j).trans_eq ha.length.symm
  rcases ha.extend h ht with ⟨v,hv,h₀⟩|⟨u,hu,h₀⟩
  · obtain ⟨f,hf,hf'⟩ := h.extend_right ha.toInterior hp h₀.right hv h₀.stop
    have hv' : 1 ≤ v-b := by linarith only [sibling g l j,h₀.length,ha.length]
    have h₂ := h.estimates hw hg hk hm h₀ hf
    refine A.child hg ha.length h₀.length (hm h₀ hf) h₂.slope ?_
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact h.compare he hk h₀ h₂ ha.right h₁ hv' hp.middle hf'
  obtain ⟨z,f,hf,hf',rfl⟩ := h.extend_left ha.toInterior hp h₀.left h₀.start hu
  have hu' : 1 ≤ a-u := by linarith only [sibling g l j,h₀.length,ha.length]
  have h₂ := h.estimates hw hg hk hm h₀ hf
  rw [← endpoint_append]
  refine A.child hg ha.length h₀.length (hm h₀ hf) h₂.slope ?_
  rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_left,add_comm (bill _ _ _)]
  exact h.compare he hk h₀ h₂ ha.left hu' h₁ hf' hp.middle

theorem Horizon.limited (h : Horizon d S y D l c N) (hw : Candidate S y l c N x w)
    (he : d.ε = g.ε) (hg : A.Gentle l) (hd : Covers g D N)
    (hN : 32*(dyad l:ℝ) ≤ N) : Limited A S y l c N x w 0 := by
  obtain ⟨J,hJ,hJ'⟩ := g.top l hN
  have ht := h.top hw A hd hJ hJ'
  refine Nat.decreasingInduction (motive := fun j _ => Limited A S y l c N x w j)
    ?_ ht (Nat.zero_le J)
  intro j hj hm
  exact h.descend hw he hg hd
    ((mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (g.stage_mono l hj)) zero_le_two).trans hJ)
    hm

end Shell

end Coordinates

end Response

end
end KPZ
