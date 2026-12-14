module

public import KPZ.Realize.Tracking

@[expose] public section

namespace KPZ.Realize

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull

variable {c : Setup} {P t r m : ℕ} {δ p ε M A : ℝ} {x : ℝ × ℝ}

structure Good (a : Strategy c P t r) (x : ℝ × ℝ) (δ : ℝ) (m : ℕ) (ω : Inputs) : Prop where
  track : ∀ i ≤ m, |((a.runs i).j ω:ℝ)-x.1*(t:ℝ)*i| ≤ δ*t*m
  price : (a.runs m).q ω+(a.runs m).e ω ≤ (x.2+δ)*t*m

theorem good_of_bounds {a : Strategy c P t r} {ω : Inputs}
    (ht : 0 < t) (hd : 0 < δ) (he : ε ≤ δ/8)
    (hv : |a.meanJ-x.1*t| ≤ ε*t)
    (hq : a.meanQ ≤ (x.2+2*ε)*t)
    (hj : ∀ i ≤ m, |deviation a i ω| ≤ δ/4*m)
    (hc : |(a.runs m).q ω - m*a.meanQ| ≤ δ/4*m)
    (hf : (a.runs m).e ω ≤ δ/4*t*m) : Good a x δ m ω := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hd' := le_mul_of_one_le_right (mul_nonneg hd.le (Nat.cast_nonneg m)) ht'
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg t))
    (Nat.cast_nonneg m)
  constructor
  · intro i hi
    have hm := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (abs_nonneg (a.meanJ-x.1*t))
    have h := abs_sub_le ((a.runs i).j ω:ℝ) (i*a.meanJ) (x.1*t*i)
    rw [mul_comm (i:ℝ),← sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i)] at h
    have hj' := hj i hi
    rw [deviation,mul_comm (i:ℝ)] at hj'
    linarith only [h,hj',hd',hu,hm,mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg m),
      mul_nonneg hd.le (Nat.cast_nonneg m)]
  linarith only [(abs_le.mp hc).2,hf,hd',hu,
    mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg m),mul_nonneg hd.le (Nat.cast_nonneg m)]

theorem good_probability {a : Strategy c P t r}
    (ht : 0 < t) (hm : 0 < m) (hd : 0 < δ)
    (he : ε ≤ δ/8) (hf : ε ≤ p*δ/24)
    (hv : |a.meanJ-x.1*t| ≤ ε*t) (hq : a.meanQ ≤ (x.2+2*ε)*t)
    (hb : a.meanE ≤ 2*ε*t)
    (hj : (inputs c.Λ).real {ω | ¬∀ i ≤ m, |deviation a i ω| ≤ δ/4*m} ≤ p/3)
    (hc : (inputs c.Λ).real {ω | δ/4*m ≤ |(a.runs m).q ω - m*a.meanQ|} ≤ p/3) :
    (inputs c.Λ).real {ω | ¬ Good a x δ m ω} ≤ p := by
  have hfee := (fee_tail a m (show 0 < δ/4*t*m by positivity)).trans
    (show m*a.meanE/(δ/4*t*m) ≤ p/3 by
      rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg m),
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg t))
          (Nat.cast_nonneg m)])
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hj
      ((measureReal_union_le _ _).trans (add_le_add hc hfee))).trans (by linarith)))
  intro ω h
  by_contra hh
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not,not_le] at hh
  exact h (good_of_bounds ht hd he hv hq hh.1 hh.2.1.le hh.2.2.le)

theorem cycles {F : Filter ℕ} {C : ℕ → Setup}
    (hx : x ∈ attainable F C P) (hd : 0 < δ) (hp : 0 < p) :
    ∃ t r : ℕ, 0 < t ∧ ∀ᶠ y in (atTop : Filter ℕ) ×ˢ F,
      ∃ a : Strategy (C y.2) P t r, (inputs (C y.2).Λ).real {ω | ¬ Good a x δ y.1 ω} ≤ p := by
  let ε := min (δ/8) (p*δ/24)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨t,r,M,ht,hM,ha⟩ := hx ε he
  let A := (2*M+1)/ε
  have hA : 0 < A := by unfold A; positivity
  have herr : 2*M/A ≤ ε*t := by
    apply le_trans _ (le_mul_of_one_le_right he.le (show (1:ℝ) ≤ t by exact_mod_cast ht))
    rw [div_le_iff₀ hA,show ε*A=2*M+1 by unfold A; field_simp]
    linarith
  refine ⟨t,r,ht,?_⟩
  have hm := (eventually_gt_atTop 0).and ((tracking_limit r (show 0 < δ/4 by positivity)
    (show 0 < p/3 by positivity)).and (price_limit A (show 0 < δ/4 by positivity)
    (show 0 < p/3 by positivity)))
  filter_upwards [hm.prod_mk ha] with y hy
  rcases hy with ⟨⟨hm,hj,hc⟩,a,h⟩
  obtain ⟨hq,hb⟩ := clip_bounds h.tail hM hA
  refine ⟨clip a A,good_probability ht hm hd (min_le_left _ _) (min_le_right _ _)
    h.velocity ?_ ?_ (hj _) (hc _ (fun _ => short_bound hA.le _))⟩
  · linarith only [h.price,hq,herr]
  linarith only [h.error,hb,herr]

end
end KPZ.Realize
