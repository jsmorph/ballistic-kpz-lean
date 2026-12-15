module

public import KPZ.Narrow.Rare

@[expose] public section

namespace KPZ.Narrow

open MeasureTheory Set Filter Penalty Road Local Junction KPZ.Lattice
open scoped Classical
noncomputable section

variable {x y z : Point} {f : Point → ℝ} {w : List Point}
  {c : Setup} {J P T : ℕ} {ω : Inputs} {K A : ℝ}

namespace Grid

variable (g : Grid)

open Activation

def fee (P : ℕ) (K : ℝ) := (1+4*toll P*K)*g.a

def rate (P : ℕ) (K : ℝ) := toll P*K*g.b

def flags (c : Setup) (P T : ℕ) (A : ℝ) (ω : Inputs) (z : Point) :=
  ind (g.failure c P T A z) ω

def price (c : Setup) (P T : ℕ) (K A : ℝ) (ω : Inputs) (z : Point) :=
  adjusted c P K ω (g.base z) - g.fee P K * z.1 -
    g.rate P K * cumulative (g.flags c P T A ω) z

theorem flags_nn (c : Setup) (P T : ℕ) (A : ℝ) (ω : Inputs) (z : Point) :
    0 ≤ g.flags c P T A ω z := Panels.bit_nonneg _

theorem rate_nn (P : ℕ) (hK : 0 ≤ K) : 0 ≤ g.rate P K :=
  mul_nonneg (mul_nonneg (toll_pos _).le hK) (Nat.cast_nonneg _)

theorem from_zero (hx : Cone 0 x) : Cone 0 (g.base x) := by
  simpa [show g.base 0 = 0 by simp [base,Access.anchor]] using g.base_cone hx

theorem good (hb : Balanced c ω) (hs : Spacing J P) (hj : J ≤ g.a)
    (hK : 0 ≤ K) (hx : Cone 0 x) (hy : Next x y) (h : ω ∉ g.gap c P x) :
    adjusted c P K ω (g.base y) - adjusted c P K ω (g.base x) ≤ g.fee P K := by
  have h₁ := g.from_zero hx
  have h₂ : Cone (g.base x) (g.stop x) := by simp [Cone,stop,future]
  obtain ⟨q,p,hp,hq,_⟩ := travel h
  have hp' := paid hb hK h₁ h₂ hp
  have hh := slow_price hb hs hK (h₁.trans h₂) (g.reserve hy hj)
  have hd : ((g.base y).1:ℝ)-(g.stop x).1 = 4*(g.a:ℝ) := by
    have he := g.run_bounds.2
    exact_mod_cast (show (g.base y).1-(g.stop x).1 = (4:ℤ)*g.a by
      simp only [stop,future,base,Access.anchor,hy.1,add_mul,one_mul]
      omega)
  rw [hd] at hh
  unfold fee
  linarith only [hp',hq,hh]

theorem duration (hy : Next x y) : ((g.base y).1:ℝ)-(g.base x).1 = g.b := by
  simp only [base,Access.anchor,hy.1,add_mul,one_mul,Int.cast_add,Int.cast_natCast,
    add_sub_cancel_left]

theorem step_price {g : Grid} (hb : Balanced c ω) (hs : Spacing J P)
    (hj : J ≤ g.a) (ht : T ≤ g.a) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hx : Cone 0 x) (hy : Next x y) (hz : g.Middle x z) :
    g.price c P T K A ω y + high A (c.saving P T z ω) ≤ g.price c P T K A ω x := by
  have he : (y.1:ℝ) = (x.1:ℝ)+1 := by rw [hy.1]; push_cast; rfl
  have h₁ := cumulative_step (g.flags_nn c P T A ω) hx hy.follows.ahead
  have h₂ := mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (g.flags_nn c P T A ω y)).trans h₁) (g.rate_nn P hK)
  have h₃ : 0 ≤ g.fee P K := by have := toll_pos P; unfold fee; positivity
  unfold price
  rw [he]
  by_cases h : ω ∈ g.failure c P T A x
  · rw [flags,ind_eq,ite_eq_left h,mul_one] at h₂
    have hh : adjusted c P K ω (g.base y) - adjusted c P K ω (g.base x) +
        high A (c.saving P T z ω) ≤ g.rate P K := by
      unfold rate high
      rw [← g.duration hy]
      split
      next ha =>
        obtain ⟨hl,hr⟩ := hz.access hy hj ht
        exact collect hb hs hK (g.from_zero hx) hl hr (hA.trans_lt ha)
      rw [add_zero]
      exact slow_price hb hs hK (g.from_zero hx) (g.base_next hy hj)
    linarith only [h₂,h₃,hh]
  have hp := g.good hb hs hj hK hx hy (fun hn => h (Or.inl hn))
  have hc := no_large (g := g) (c := c) (P := P) (T := T) (A := A) (ω := ω)
    (fun hn => h (Or.inr hn)) hz
  rw [high,ite_eq_right hc.not_gt]
  linarith only [hp,h₂,mul_nonneg (g.rate_nn P hK) (g.flags_nn c P T A ω x)]

theorem intermediate (h : Follows x y) : ∃ z, Next x z ∧ Later z y := by
  refine ⟨(x.1+1,min (x.2+1) y.2),?_⟩
  unfold Follows Later at h
  simp only [Next,Later,true_and]
  omega

theorem middle_exists (x : Point) : ∃ z, g.Middle x z := by
  refine ⟨((g.base x).1+4*g.a,(g.base x).2),?_⟩
  have := g.aspect
  have := g.a_pos
  simp only [Middle]
  omega

structure Conditions (g : Grid) (c : Setup) (J P T : ℕ) (K A : ℝ) (ω : Inputs) : Prop where
  bal : Balanced c ω
  space : Spacing J P
  room : J ≤ g.a
  pad : T ≤ g.a
  fee : 0 ≤ K
  cutoff : 0 ≤ A

namespace Conditions

variable {g : Grid} (h : g.Conditions c J P T K A ω)

include h

theorem mono {x y : Point} (hx : Cone 0 x) (hy : Later x y) :
    g.price c P T K A ω y ≤ g.price c P T K A ω x := by
  by_cases he : x = y
  · exact he ▸ le_rfl
  have hl : x.1 < y.1 := by
    have : x.1 ≠ y.1 := fun e => he (Prod.ext e (by unfold Later at hy; omega))
    exact lt_of_le_of_ne hy.cone.time this
  obtain ⟨z,hz,hz'⟩ := intermediate ⟨hy,hl⟩
  obtain ⟨w,hw⟩ := g.middle_exists x
  have hs := step_price h.bal h.space h.room h.pad h.fee h.cutoff hx hz hw
  exact (mono (hx.trans hz.follows.ahead.1) hz').trans
    ((le_add_of_nonneg_right (high_nonneg h.cutoff _)).trans hs)
termination_by (y.1-x.1).toNat
decreasing_by have := hz.1; omega

theorem saving (hx : Cone 0 x) (hy : Follows x y) (hz : g.Middle x z) :
    g.price c P T K A ω y + high A (c.saving P T z ω) ≤ g.price c P T K A ω x := by
  obtain ⟨u,hu,hu'⟩ := intermediate hy
  exact (add_le_add_left (h.mono (hx.trans hu.follows.ahead.1) hu') _).trans
    (step_price h.bal h.space h.room h.pad h.fee h.cutoff hx hu hz)

end Conditions

end Grid

end
end KPZ.Narrow
