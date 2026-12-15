module

public import KPZ.ReferenceCompact.Movement
public import KPZ.Interpolation.Rectangle

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}
variable {a₀ a₁ b₀ b₁ i₀ i₁ j₀ j₁ : ℤ}
open Interpolation
variable {v₀ v₁ : Vertex}

def grid (X : ℝ) := embed (X^2) (X^3/2)

def value (v : Vertex) : Environment → ℝ := arc v.2.1 v.2.2.2 v.1 v.2.2.1

structure Within (K X : ℝ) (v : Vertex) : Prop where
  big : 1 ≤ K
  large : 10*K^2 ≤ X
  left : |(v.1:ℝ)| ≤ K*X^2/2
  right : |(v.2.2.1:ℝ)| ≤ K*X^2/2
  start : |(v.2.1:ℝ)| ≤ K*X^3/4
  stop : |(v.2.2.2:ℝ)| ≤ K*X^3/4
  gap : X^3 ≤ 2*K*((v.2.2.2:ℝ)-v.2.1)

theorem Within.unit (h : Within K X v₀) : 1 ≤ X :=
  by linarith only [h.large,one_le_pow₀ h.big (n := 2)]

theorem Within.valid (h : Within K X v₀) :
    Valid K X v₀.2.1 v₀.2.2.2 v₀.1 v₀.2.2.1 := by
  obtain ⟨i,a,j,b⟩ := v₀
  have hx := zero_lt_one.trans_le h.unit
  have hk := zero_lt_one.trans_le h.big
  have hg : X^3 ≤ 2*K*((b:ℝ)-a) := h.gap
  have hp : (a:ℝ) < b := by
    by_contra! he
    exact (not_lt_of_ge (hg.trans (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (sub_nonpos.mpr he)))) (by positivity)
  have hs : (span a b:ℝ) = 2*((b:ℝ)-a) := by
    exact_mod_cast span_cast (Int.cast_le.mp hp.le)
  have he : ((j-i+(b-a):ℤ):ℝ) - span a b/2 = j-(i:ℝ) := by rw [hs];push_cast;ring
  have hl : |(j:ℝ)-i| ≤ K*X^2 := by
    apply (abs_sub _ _).trans
    linarith only [show |(i:ℝ)| ≤ K*X^2/2 from h.left,show |(j:ℝ)| ≤ K*X^2/2 from h.right]
  refine ⟨h.big,h.unit,?_,?_,?_,?_⟩
  · dsimp only
    rw [hs]
    linarith only [hg]
  · dsimp only
    rw [hs]
    have h₁ : |(a:ℝ)| ≤ K*X^3/4 := h.start
    have h₂ : |(b:ℝ)| ≤ K*X^3/4 := h.stop
    linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2]
  · dsimp only
    rwa [he]
  dsimp only
  rw [he,hs]
  refine hl.trans ?_
  apply le_of_mul_le_mul_left _ hk
  linarith only [mul_le_mul_of_nonneg_right h.large (sq_nonneg X),hg]

theorem Within.bound (h : Within K X v₀) (hu : 1 ≤ u) :
    Except field (24*exp (-u)) (fun z => |value v₀ z| ≤ margin K*u^3*X) :=
  h.valid.bound hu

def Adjacent (D : ℝ) (v w : Vertex) :=
  |(w.1:ℝ)-v.1| ≤ D^2 ∧ 2*|(w.2.1:ℝ)-v.2.1| ≤ D^3 ∧
  |(w.2.2.1:ℝ)-v.2.2.1| ≤ D^2 ∧ 2*|(w.2.2.2:ℝ)-v.2.2.2| ≤ D^3

theorem Adjacent.symm (h : Adjacent D v₀ v₁) : Adjacent D v₁ v₀ := by
  unfold Adjacent
  rw [abs_sub_comm,abs_sub_comm (v₀.2.1:ℝ),abs_sub_comm (v₀.2.2.1:ℝ),
    abs_sub_comm (v₀.2.2.2:ℝ)]
  exact h

theorem Within.delta (h : Within K X v₀) (h' : Within K X v₁)
    (hD : 1 ≤ D) (hD' : D ≤ K*X) (hd : Adjacent D v₀ v₁)
    (ht : v₁.2.1 ≤ v₀.2.1) (hu : 1 ≤ u) :
    Except field (136*exp (-u)) (fun z =>
      |value v₀ z - value v₁ z| ≤ (4*margin K+4)*u^3*D) := by
  let a := v₁.2.1
  let b := v₀.2.2.2
  have hb : X^3 ≤ 2*K*((b:ℝ)-a) := h.gap.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (Int.cast_le.mpr ht) _)
      (by linarith only [h.big]))
  have h₁ : Within K X (v₀.1,a,v₀.2.2.1,b) :=
    ⟨h.big,h.large,h.left,h.right,h'.start,h.stop,hb⟩
  have h₂ : Within K X (v₁.1,a,v₀.2.2.1,b) :=
    ⟨h.big,h.large,h'.left,h.right,h'.start,h.stop,hb⟩
  have h₃ : Within K X (v₁.1,a,v₀.2.2.1,v₁.2.2.2) :=
    ⟨h.big,h.large,h'.left,h.right,h'.start,h'.stop,h'.gap⟩
  have hl := h.valid.first h₂.valid hD hD' hd.2.1 hd.1 h₁.valid hu
  have hr := h₂.valid.last h'.valid hD hD' hd.2.2.2 hd.2.2.1 h₃.valid hu
  rw [show 136*exp (-u) = 70*exp (-u)+66*exp (-u) by ring]
  apply (hl.and hr).imp
  rintro z ⟨ha,hc⟩
  apply le_trans (abs_sub_le _ (arc a b v₁.1 v₀.2.2.1 z) _)
  apply (add_le_add ha hc).trans
  exact le_of_eq (by ring)

end
end KPZ.ReferenceCompact
