module

public import KPZ.Tests.Repeated

@[expose] public section

namespace KPZ.Hull

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Set

structure Realizes {c : Setup} {P t r : ℕ}
    (a : Strategy c P t r) (x : ℝ × ℝ) (ε M : ℝ) : Prop where
  tail : Tail (inputs c.Λ) (fun ω => |a.q ω|) M
  velocity : |a.meanJ-x.1*t| ≤ ε*t
  price : a.meanQ ≤ (x.2+ε)*t
  error : a.meanE ≤ ε*t

def Approx (F : Filter ℕ) (C : ℕ → Setup) (P : ℕ) (x : ℝ × ℝ) (ε : ℝ) :=
  ∃ t r : ℕ, ∃ M : ℝ, 0 < t ∧ 0 ≤ M ∧
    ∀ᶠ n in F, ∃ a : Strategy (C n) P t r, Realizes a x ε M

def attainable (F : Filter ℕ) (C : ℕ → Setup) (P : ℕ) : Set (ℝ × ℝ) :=
  {x | ∀ ε : ℝ, 0 < ε → Approx F C P x ε}

variable {F : Filter ℕ} {C : ℕ → Setup} {P r t : ℕ} {x y : ℝ × ℝ}
  {ε δ M : ℝ} {c : Setup} {a : Strategy c P t r}

theorem Realizes.mono (ha : Realizes a x ε M)
    (hv : |x.1-y.1|+ε ≤ δ) (hq : x.2+ε ≤ y.2+δ) : Realizes a y δ M := by
  have he : ε ≤ δ := (le_add_of_nonneg_left (abs_nonneg _)).trans hv
  refine ⟨ha.tail,?_,ha.price.trans (mul_le_mul_of_nonneg_right hq (by positivity)),
    ha.error.trans (mul_le_mul_of_nonneg_right he (by positivity))⟩
  have hx := abs_sub_le a.meanJ (x.1*t) (y.1*t)
  have ht := abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t)
  rw [← sub_mul,abs_mul,ht] at hx
  linarith only [hx,ha.velocity,mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg t)]

theorem Approx.mono (ha : Approx F C P x ε) (hv : |x.1-y.1|+ε ≤ δ)
    (hq : x.2+ε ≤ y.2+δ) : Approx F C P y δ := by
  obtain ⟨t,r,M,ht,hM,h⟩ := ha
  refine ⟨t,r,M,ht,hM,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨a,ha⟩ := hn
  exact ⟨a,ha.mono hv hq⟩

theorem vertical {u v w : ℝ} (h : (u,v) ∈ attainable F C P) (hw : v ≤ w) :
    (u,w) ∈ attainable F C P := by
  intro ε he
  exact (h ε he).mono (by simp) (add_le_add_left hw _)

theorem closed (F : Filter ℕ) (C : ℕ → Setup) (P : ℕ) : IsClosed (attainable F C P) := by
  apply isClosed_of_closure_subset
  intro x hx ε he
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx _ (half_pos he)
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,abs_sub_comm x.1] at hd
  apply (hy _ (half_pos he)).mono
  · linarith only [hd.1]
  linarith only [(abs_lt.mp hd.2).1]

theorem nonneg [F.NeBot] (hx : x ∈ attainable F C P) : 0 ≤ x.2 := by
  by_contra! h
  obtain ⟨t,r,M,ht,_,ha⟩ := hx (-x.2/3) (by linarith)
  obtain ⟨n,a,ha⟩ := ha.exists
  have ht' : (0:ℝ) < t := by positivity
  linarith only [ha.price,ha.error,a.nonnegative ht,mul_neg_of_neg_of_pos h ht']

theorem Realizes.meanJ (ha : Realizes a x ε M) (ht : 0 < t) :
    |a.meanJ/t-x.1| ≤ ε := by
  have ht' : (0:ℝ) < t := by positivity
  rw [div_sub' ht'.ne',mul_comm _ x.1,abs_div,abs_of_pos ht',div_le_iff₀ ht']
  exact ha.velocity

theorem Realizes.meanQ (ha : Realizes a x ε M) (ht : 0 < t) :
    a.meanQ/t ≤ x.2+ε := (div_le_iff₀ (by positivity)).mpr ha.price

theorem Realizes.meanE (ha : Realizes a x ε M) (ht : 0 < t) :
    a.meanE/t ≤ ε := (div_le_iff₀ (by positivity)).mpr ha.error

end
end KPZ.Hull
