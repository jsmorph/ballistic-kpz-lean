module

public import KPZ.Bracket.Control

@[expose] public section

namespace KPZ.Bracket

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ ρ ν : LineLaw} {Q : FieldLaw} {τ : Time} {F : Passage} {f g : Line}
  {w : Pair} {a b c d x y z v p q r s t u ε δ B C D E K L R : ℝ}

open Drift.Parabola

theorem Control.gain_upper (h : Control τ E y w) (p : ℝ) :
    gain τ (linearDrift p) y w ≤ τ.val*p^2+E := by
  linarith only [(abs_le.mp (h.2.2 p)).2, mul_nonneg (le_of_lt τ.property) (sq_nonneg p)]

theorem Control.gain_lower (h : Control τ E y w) (p : ℝ) :
    τ.val*p^2/8-E ≤ gain τ (linearDrift p) y w := by
  linarith only [(abs_le.mp (h.2.2 p)).1]

theorem Control.close (h : Control τ E y w) (hr : 1 ≤ r) (hp : |p| ≤ r)
    (hx : Stationary.Maximizer τ (w.1+linearDrift p) w.2 y x) :
    x-y ≤ 4*τ.val*r^2+2*E := by
  have ht : 0 ≤ τ.val := le_of_lt τ.property
  have hh : (p+1)^2 ≤ (2*r)^2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg (show 0 ≤ 2*r by linarith),abs_le]
    constructor <;> linarith [abs_le.mp hp])
  linarith only [h.price hx (p+1),h.gain_lower p,h.gain_upper (p+1),
    mul_le_mul_of_nonneg_left hh ht,mul_nonneg ht (sq_nonneg p)]

theorem Control.far_right (h : Control τ E y w) (hD : 1 ≤ D) (hE : 0 ≤ E)
    (hx : Stationary.Maximizer τ (w.1+linearDrift D) w.2 y x) :
    τ.val*D/8-2*E ≤ x-y := by
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hD)
  linarith only [h.price hx 0,h.gain_lower D,h.gain_upper 0,le_mul_of_one_le_left hE hD]

theorem Control.far_left (h : Control τ E y w) (hD : 1 ≤ D) (hE : 0 ≤ E)
    (hx : Stationary.Maximizer τ (w.1+linearDrift (-D)) w.2 y x) :
    τ.val*D/8-2*E ≤ y-x := by
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hD)
  linarith only [h.price hx 0,h.gain_lower (-D),h.gain_upper 0,le_mul_of_one_le_left hE hD]

def Left (τ : Time) (f : Line) (F : Passage) (y B : ℝ) :=
  ∃ x : ℝ, x ≤ B ∧ Stationary.Maximizer τ f F y x

def Right (τ : Time) (f : Line) (F : Passage) (y B : ℝ) :=
  ∃ x : ℝ, B ≤ x ∧ Stationary.Maximizer τ f F y x

theorem Left.mono (h : Left τ f F z B) (hm : Monge F)
    (hl : localized τ (f,F)) (hyz : y ≤ z) : Left τ f F y B := by
  obtain ⟨x,hx,he⟩ := h
  obtain ⟨u,hu⟩ := (hl.maximizes y).1
  rcases le_total u x with h|h
  · exact ⟨u,h.trans hx,hu⟩
  refine ⟨x,hx,le_antisymm ((hl.maximizes y).2 (mem_range_self x)) ?_⟩
  have hi := (hl.maximizes z).2 (mem_range_self u)
  simp only [Stationary.Maximizer,offer] at he hu hi ⊢
  linarith only [hi,hu,he,hm 0 τ.val τ.property x u y z h hyz]

theorem Right.mono (h : Right τ f F y B) (hm : Monge F)
    (hl : localized τ (f,F)) (hyz : y ≤ z) : Right τ f F z B := by
  obtain ⟨x,hx,he⟩ := h
  obtain ⟨u,hu⟩ := (hl.maximizes z).1
  rcases le_total x u with h|h
  · exact ⟨u,hx.trans h,hu⟩
  refine ⟨x,hx,le_antisymm ((hl.maximizes z).2 (mem_range_self x)) ?_⟩
  have hi := (hl.maximizes y).2 (mem_range_self u)
  simp only [Stationary.Maximizer,offer] at he hu hi ⊢
  linarith only [hi,hu,he,hm 0 τ.val τ.property u x y z h hyz]

end
end KPZ.Bracket
