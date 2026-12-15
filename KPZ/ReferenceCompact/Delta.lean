module

public import KPZ.ReferenceCompact.Grid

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

theorem near_grid (hX : 0 < X) (h : dist (grid X v₀) (grid X v₁) ≤ d^3)
    (hd : d ≤ 1) : Adjacent (d*X) v₀ v₁ := by
  simp only [grid,embed,Prod.dist_eq,Real.dist_eq,max_le_iff] at h
  have space {i j : ℤ} (he : |(i:ℝ)/X^2 - j/X^2| ≤ d^3) :
      |(j:ℝ)-i| ≤ (d*X)^2 := by
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < X^2),div_le_iff₀ (by positivity)] at he
    rw [abs_sub_comm,mul_pow]
    apply he.trans
    have hh := mul_le_mul_of_nonneg_left hd (sq_nonneg d)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith
  have time {i j : ℤ} (he : |(i:ℝ)/(X^3/2)-j/(X^3/2)| ≤ d^3) :
      2*|(j:ℝ)-i| ≤ (d*X)^3 := by
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < X^3/2),div_le_iff₀ (by positivity)] at he
    rw [abs_sub_comm,mul_pow]
    linarith only [he]
  exact ⟨space h.1,time h.2.1,space h.2.2.1,time h.2.2.2⟩

theorem Adjacent.eq (h : Adjacent D v₀ v₁) (hd : 0 ≤ D) (hd' : D < 1) : v₀ = v₁ := by
  have he {i j : ℤ} (h : |(j:ℝ)-i| < 1) : i = j := by
    have hz : |j-i| < (1:ℤ) := by exact_mod_cast h
    rw [abs_lt] at hz
    omega
  have hs := pow_lt_one₀ hd hd' (by decide : (2:ℕ) ≠ 0)
  have ht := pow_lt_one₀ hd hd' (by decide : (3:ℕ) ≠ 0)
  refine Prod.ext (he (h.1.trans_lt hs)) (Prod.ext (he ?_)
    (Prod.ext (he (h.2.2.1.trans_lt hs)) (he ?_)))
  · linarith only [h.2.1,ht]
  linarith only [h.2.2.2,ht]

theorem Within.increment (h : Within K X v₀) (h' : Within K X v₁) (hu : 1 ≤ u) :
    Except field (136*exp (-u)) (fun z =>
      |value v₀ z - value v₁ z| ≤ (4*margin K+4)*u^3*
        (dist (grid X v₀) (grid X v₁)^(1/3:ℝ)*X)) := by
  let d := dist (grid X v₀) (grid X v₁)^(1/3:ℝ)
  have hd : 0 ≤ d := by unfold d;positivity
  have he : d^3 = dist (grid X v₀) (grid X v₁) := by
    unfold d
    rw [← Real.rpow_mul_natCast dist_nonneg]
    norm_num
  have hc := margin_pos h.big
  have hv := zero_lt_one.trans_le hu
  have hx := zero_lt_one.trans_le h.unit
  have hp := exp_pos (-u)
  rcases le_total d 1 with hd'|hd'
  · have ha := near_grid hx he.ge hd'
    have hl : d*X ≤ K*X := mul_le_mul_of_nonneg_right (hd'.trans h.big) hx.le
    rcases lt_or_ge (d*X) 1 with ht|ht
    · have hh := ha.eq (by positivity) ht
      subst v₁
      refine (Except.of_ae (Eventually.of_forall fun z => ?_)).mono (by positivity)
      rw [sub_self,abs_zero]
      positivity
    rcases le_total v₁.2.1 v₀.2.1 with hh|hh
    · exact h.delta h' ht hl ha hh hu
    apply (h'.delta h ht hl ha.symm hh hu).imp
    intro _ hz
    rwa [abs_sub_comm]
  have hh := (h.bound hu).and (h'.bound hu)
  refine (hh.mono (by linarith only [hp] :
    24*exp (-u)+24*exp (-u) ≤ 136*exp (-u))).imp ?_
  rintro z ⟨h₁,h₂⟩
  apply le_trans (abs_sub _ _)
  apply (add_le_add h₁ h₂).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx.le hd') (by positivity))
  linarith only [show 0 ≤ u^3*X by positivity,show 0 ≤ margin K*u^3*X by positivity]

end
end KPZ.ReferenceCompact
