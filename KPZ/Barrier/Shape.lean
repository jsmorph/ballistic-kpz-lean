module

public import KPZ.Barrier.Repair

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields

variable {n i j k L : ℕ} {ω : Sample n} {Z : Zone}
  {P Q : Track} {x y z : ℤ} {a b r e c : ℝ}

def dist (x y : ℤ) := |(y:ℝ)-x|

def span (i j : ℕ) : ℝ := (j:ℝ)-i

structure Estimates (Z : Zone) (ω : Sample n) (i j : ℕ) (e c : ℝ) : Prop where
  lower : ∀ P, Walk Z ω i j P → -e ≤ charge P i j
  short : ∀ P, Walk Z ω i j P → span i j < e → c*dist (P.site i) (P.site j) ≤ e
  far : ∀ P, Walk Z ω i j P → e ≤ span i j → span i j/4 < dist (P.site i) (P.site j) →
    c*(span i j + dist (P.site i) (P.site j)) ≤ charge P i j
  near : ∀ P, Walk Z ω i j P → e ≤ span i j → dist (P.site i) (P.site j) ≤ span i j/2 →
    shapeCost (j-i:ℕ) (P.site i) (P.site j) - e ≤ charge P i j
  upper : ∀ x ∈ Z.domain, ∀ y ∈ Z.domain, e ≤ span i j → dist x y ≤ span i j/2 →
    ∃ P, Walk Z ω i j P ∧ P.site i = x ∧ P.site j = y ∧
      charge P i j ≤ shapeCost (j-i:ℕ) x y + e

def Uniform (Z : Zone) (L : ℕ) (e c : ℝ) (ω : Sample n) :=
  ∀ i j, i ≤ j → j ≤ n → j ≤ i+L → Estimates Z ω i j e c

theorem span_eq (hij : i ≤ j) : span i j = (↑((j-i:ℕ):ℝ≥0) : ℝ) := by
  rw [span,NNReal.coe_natCast,Nat.cast_sub hij]

theorem span_zero (i : ℕ) : span i i = 0 := sub_self _

theorem dist_nonneg (x y : ℤ) : 0 ≤ dist x y := abs_nonneg _

theorem dist_self (x : ℤ) : dist x x = 0 := by simp [dist]

theorem dist_symm (x y : ℤ) : dist x y = dist y x := abs_sub_comm _ _

theorem dist_triangle (x y z : ℤ) : dist x z ≤ dist x y + dist y z := by
  rw [add_comm]
  exact abs_sub_le _ _ _

theorem Uniform.saving (h : Uniform Z L e c ω) (hj : j ≤ n) (hL : j ≤ i+L)
    (hp : Walk Z ω i j P) : SavingsBound P i j e := by
  intro k l hik hkl hlj
  exact (h _ _ hkl (by omega) (by omega)).lower _ (hp.sub hik hlj)

theorem Estimates.central (h : Estimates Z ω i j e c) (hc : 0 < c) (he : 0 < e) (ht : e ≤ span i j)
    (hp : Walk Z ω i j P) (hb : charge P i j ≤ c*span i j/4) :
    dist (P.site i) (P.site j) ≤ span i j/4 := by
  by_contra! hd
  have h₀ := dist_nonneg (P.site i) (P.site j)
  linarith only [h.far _ hp ht hd,hb,mul_pos hc (he.trans_le ht),mul_nonneg hc.le h₀]

theorem Uniform.vertical (h : Uniform Z L e c ω) (he : 0 < e)
    (hx : x ∈ Z.domain) (hij : i ≤ j) (hj : j ≤ n) (hL : j ≤ i+L) :
    ∃ P, Walk Z ω i j P ∧ P.site i = x ∧ P.site j = x ∧ Low P i j ((speed+3)*e) := by
  rcases le_or_gt e (span i j) with ht|ht
  · obtain ⟨P,hp,hi,hj',hl⟩ := (h i j hij hj hL).upper _ hx _ hx ht
      (by rw [dist_self]; linarith)
    simp only [shapeCost,sub_self,zero_div,loss_zero,mul_zero,zero_add] at hl
    exact ⟨P,hp,hi,hj',(h.saving hj hL hp).low.mono (by linarith [mul_pos speed_pos he])⟩
  refine ⟨stay x,stay_walk hx hj,rfl,rfl,(stay_low _ _ _).mono ?_⟩
  unfold span at ht
  linarith [mul_le_mul_of_nonneg_left ht.le speed_pos.le]

theorem Uniform.repair (h : Uniform Z L e c ω) (he : 0 < e) (hd : 12*Z.radius ≤ e)
    (hij : i ≤ j) (hj : j ≤ n) (hL : j ≤ i+L) (ht : e ≤ span i j)
    (hp : Walk Z ω 0 j P) (hl : Low P 0 j a) (hx : dist (P.site i) (P.site j) ≤ span i j/4)
    (hy : y ∈ Z.domain) (hy' : dist (P.site j) y ≤ 3*Z.radius) :
    ∃ Q, Walk Z ω 0 j Q ∧ Q.site 0 = P.site 0 ∧ Q.site j = y ∧ Low Q 0 j (a+(4+speed)*e) := by
  have hd' := dist_triangle (P.site i) (P.site j) y
  have hu : dist (P.site i) y ≤ span i j/2 := by linarith
  have h₁ := h i j hij hj hL
  have hh := h₁.near _ (hp.sub (Nat.zero_le i) le_rfl) ht (by linarith)
  obtain ⟨Q,hq,hs,hs',hq'⟩ := h₁.upper _ (hp.1 _ (Nat.zero_le _) hij) _ hy ht hu
  have hi := he.trans_le ht
  rw [span_eq hij] at hi hx hu
  have hs₁ := shape_change (NNReal.coe_pos.mp hi) (x := P.site i) (y := P.site j)
    (z := y) (by unfold dist at hx; linarith) hu
  have hb : charge Q i j ≤ charge P i j + (2+speed)*e := by
    unfold dist at hy'
    linarith only [hh,hq',hs₁,mul_le_mul_of_nonneg_left
      (show 4*|(y:ℝ)-P.site j| ≤ e by linarith [Z.nonneg]) speed_pos.le]
  have hs₀ := speed_pos
  refine ⟨glue P Q i,(hp.sub le_rfl hij).glue hq hs.symm,site_left _ _ (Nat.zero_le _),
    (site_right hs.symm hij).trans hs',?_⟩
  exact (hl.replace hij (h.saving hj hL hq) hb he.le (by positivity)).mono (by linarith)

end
end KPZ.Barrier
