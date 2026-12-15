module

public import KPZ.Superlinear.Repeat

@[expose] public section

namespace KPZ.Superlinear

open MeasureTheory Filter Topology Real
open Fields Calibration Fields.Contact PressureBlocks PressureBlocks.Dyad
open scoped NNReal ENNReal
noncomputable section

variable {α p q x y ε K : ℝ} {i j : ℕ}

open scoped Witness

variable {H n k : ℕ} {D : Box} {x y : ℤ} {r s b : ℝ}

theorem padded (h : n+k*n+n ≤ H) (hp : p ≤ (law D n).real (crossing {x} {y} r))
    (he : (1-p)^k ≤ ε) (hε : ε ≤ 1)
    (hv : ∀ j : ℕ, n ≤ j → j ≤ H → ∀ z : ℤ, 1-ε ≤ (clocks j).real (offer j z z s))
    (hb : s+(r+s) ≤ b) :
    1-3*ε ≤ (clocks H).real (offer H 0 |y-x| b) := by
  let A := block n (k*n) {x}
  let B := block n (k*n) {y}
  let f : Node → Node := fun _ => (0,x)
  let g : Node → Node := fun _ => (H,y)
  have hn : n+k*n ≤ H := by omega
  have hl : 1-ε ≤ (grid 1 H).real (link A B r) := by
    have hr := (repeat_trials hp hn).trans he
    rw [probReal_compl_eq_one_sub (reads hn x y r).measurable] at hr
    exact sub_le_comm.mp hr
  have hf (a) (ha : a ∈ A) : 1-ε ≤ (grid 1 H).real (deal (f a) a s) := by
    have ht := ha.1.2.trans hn
    rw [deal_prob (show (f a).1 ≤ a.1 from Nat.zero_le _) ht]
    simpa only [f,Nat.sub_zero,show a.2 = x from ha.2] using hv _ ha.1.1 ht x
  have hm (b) (hb : b ∈ B) : b.1 ≤ (g b).1 := hb.1.2.trans hn
  have hg (b) (hb : b ∈ B) : 1-ε ≤ (grid 1 H).real (deal b (g b) s) := by
    rw [deal_prob (hm _ hb) (show (g b).1 ≤ H from le_rfl)]
    have hx := hb.1.2
    rw [show b.2 = y from hb.2]
    exact hv (H-b.1) (by omega) (by omega) _
  have hz : 0 ≤ 1-ε := sub_nonneg.mpr hε
  have h₁ := (mul_le_mul_of_nonneg_right hl hz).trans
    (append_test A r g hm (fun _ _ => le_rfl) hg)
  have hu : ∀ c ∈ g '' B, c.1 ≤ H := by rintro _ ⟨c,_,rfl⟩; exact le_rfl
  have h₂ := (mul_le_mul_of_nonneg_right h₁ hz).trans
    (prepend_test hu (r+s) f (fun _ ha => ha.1.2.trans hn) hf)
  have hs : f '' A ⊆ level 0 {x} := by rintro _ ⟨a,_,rfl⟩; exact ⟨rfl,rfl⟩
  have ht : g '' B ⊆ level H {y} := by rintro _ ⟨a,_,rfl⟩; exact ⟨rfl,rfl⟩
  have h₃ := h₂.trans (measureReal_mono (link_mono hs ht hb) (measure_ne_top _ _))
  rw [level_offer (Nat.zero_le _) le_rfl,Nat.sub_zero,offers_singleton,offer_prob] at h₃
  exact le_trans (by nlinarith only [mul_nonneg (sq_nonneg ε) hz,sq_nonneg ε]) h₃

theorem wait_offer {t : ℝ≥0} (ht : 0 < t) (hs : 0 < s) (hs' : s ≤ speed*t)
    (hb : B t 0 + beta t * exp 1 ≤ ε*s) (x : ℤ) :
    1-ε ≤ (clocks t).real (offer t x x s) := by
  rw [offer_prob,sub_self,abs_zero]
  let u := (clocks t).real {ω | Q0 t 0 0 ω < s-0}
  have h := mean_from_lower ht hs.le (le_refl (0:ℝ)) (le_refl u)
  have h₁ : 1-ε ≤ u := by
    apply le_of_mul_le_mul_right _ hs
    linarith only [h,hb]
  apply h₁.trans (real_mono_ae ?_)
  filter_upwards [finite_depth t] with ω hd hw
  exact offer_of_Q0 (hd _) hs' (by simpa using (show Q0 t 0 0 ω < s-0 from hw))

end
end KPZ.Superlinear
