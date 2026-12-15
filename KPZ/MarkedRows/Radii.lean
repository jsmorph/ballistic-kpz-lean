module

public import KPZ.MarkedRows.Marks
public import KPZ.MarkedRows.Starts

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Barrier Fields Centered Real

variable {n : ℕ} {s : ℝ≥0} {ω : Sample n} {x : ℕ → ℤ} {R : Fin n → ℝ}
  {C D p A : ℝ} {Y : ℤ → Slice → ℝ}

def radii (s : ℝ≥0) (C D p : ℝ) (Y : ℤ → Slice → ℝ)
    (x : ℕ → ℤ) (ω : Sample n) (i : Fin n) :=
  radius C D p (Y (x i.val/size s) (ω i))
    (Q0 s (x i.val) (x (i.val+1)) (ω i) / beta s)

theorem radii_one (s : ℝ≥0) (C D p : ℝ) (Y : ℤ → Slice → ℝ)
    (x : ℕ → ℤ) (ω : Sample n) (i : Fin n) : 1 ≤ radii s C D p Y x ω i := le_max_left _ _

theorem radii_measurable {X : Sample n → ℕ → ℤ} (hX : Measurable X)
    (hY : Marks s C D p A Y) (i : Fin n) :
    Measurable (fun ω => radii s C D p Y (X ω) ω i) := by
  let F (a : ℤ × ℤ) (ν : Slice) :=
    radius C D p (Y (a.1/size s) ν) (Q0 s a.1 a.2 ν / beta s)
  have hm : Measurable (Function.uncurry F) := by
    apply measurable_from_prod_countable_right
    intro a
    change Measurable (F a)
    have hz : Measurable (fun ν => Y (a.1/size s) ν ^ p) :=
      (hY.measurable (a.1/size s)).pow_const p
    have hq : Measurable (fun ν => Q0 s a.1 a.2 ν / beta s) :=
      (measurable_Q0 s a.1 a.2).div_const _
    unfold F radius rate
    exact measurable_const.max ((measurable_const.add
      (measurable_const.mul hq)).add (measurable_const.mul hz))
  have hg : Measurable (fun ω => ((X ω i.val,X ω (i.val+1)),ω i)) :=
    (((measurable_pi_apply i.val).comp hX).prodMk
      ((measurable_pi_apply (i.val+1)).comp hX)).prodMk (measurable_pi_apply i)
  change Measurable ((Function.uncurry F) ∘ (fun ω => ((X ω i.val,X ω (i.val+1)),ω i)))
  exact hm.comp hg

def pathMarks (s : ℝ≥0) (p : ℝ) (Y : ℤ → Slice → ℝ) (x : ℕ → ℤ) (ω : Sample n) :=
  ∑ i : Fin n, Y (x i.val/size s) (ω i)^p

def total (s : ℝ≥0) (ω : Sample n) := Q0 (n*s) 0 0 (slab 0 n ω) / beta s

theorem chosen {P : Track} (hC : 1 ≤ C) (hD : 1 ≤ D) (h : Optimal n s (n*s) 0 ω P)
    (hx : ∀ j ≤ n, P.site j = x j) (hd : ∀ i y, FiniteDepth (ω i) y)
    (hy : ∀ i, Protected s C D p Y (ω i)) :
    Chosen s ω x (radii s C D p Y x ω) ∧
    (∑ i, radii s C D p Y x ω i) ≤
      n*(1+C) + (C+D)*total s ω + (C^2+D^2)*pathMarks s p Y x ω := by
  obtain ⟨hr,hs⟩ := step_costs h hx hd
  have hf (i : Fin n) := hy i _ _ (hr i)
  refine ⟨⟨(hx 0 (Nat.zero_le _)).symm.trans h.start,(hx n le_rfl).symm.trans h.finish,
    ⟨P,h,hx⟩,radii_one _ _ _ _ _ _ _,fun i => (hf i).2.jump,fun i => (hf i).2.reference,
    fun i => (hf i).2.leg⟩,?_⟩
  have he (i : Fin n) : radii s C D p Y x ω i =
      1+C + (C+D)*(Q0 s (x i.val) (x (i.val+1)) (ω i)/beta s) +
        (C^2+D^2)*Y (x i.val/size s) (ω i)^p := (hf i).1
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.sum_div,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hs (beta_pos _).le) (by linarith))) le_rfl

def budget (s : ℝ≥0) (C D : ℝ) (Z : Sample n → ℝ) (ω : Sample n) :=
  2*(n*(1+C) + (C+D)*total s ω + (C^2+D^2)*Z ω)

def toll (C D : ℝ) := (1/6)/(C^2+D^2)

theorem toll_pos (hC : 1 ≤ C) (D : ℝ) : 0 < toll C D := by
  have := zero_lt_one.trans_le hC
  unfold toll
  positivity

theorem absorb {Z : Sample n → ℝ} (hC : 1 ≤ C) (hs : 2 ≤ spatialWidth s)
    (h : Chosen s ω x R) (hr : (∑ i, R i) ≤
      n*(1+C) + (C+D)*total s ω + (C^2+D^2)*pathMarks s p Y x ω)
    (hz : pathMarks s p Y x ω ≤ Z ω + toll C D * variation n (fun j => x j / size s)) :
    (∑ i, R i) ≤ budget s C D Z ω := by
  have hu := hz.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h.variation hs) (toll_pos hC D).le))
  have hc := zero_lt_one.trans_le hC
  have hv := mul_le_mul_of_nonneg_left hu (show 0 ≤ C^2+D^2 by positivity)
  rw [mul_add,← mul_assoc (C^2+D^2),toll,mul_div_cancel₀ _ (by positivity)] at hv
  unfold budget
  linarith only [hr,hv]

end
end KPZ.MarkedRows
