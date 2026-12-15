module

public import KPZ.MarkedRows.Variation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

def level (k : ℕ) : ℝ := k + 1
def scale (k : ℕ) := exp (-(level k)/2)
def price (m k : ℕ) : ℝ := (k + 2 : ℝ)^m
def mass (m k : ℕ) : ℝ := price m k * scale k

theorem level_ge (k : ℕ) : 1 ≤ level k := le_add_of_nonneg_left (Nat.cast_nonneg _)
theorem scale_pos (k : ℕ) : 0 < scale k := exp_pos _
theorem scale_le (k : ℕ) : scale k ≤ 1 := exp_le_one_iff.mpr (by linarith [level_ge k])
theorem price_pos (m k : ℕ) : 0 < price m k := by unfold price;positivity
theorem mass_pos (m k : ℕ) : 0 < mass m k := mul_pos (price_pos _ _) (scale_pos _)

theorem mass_summable (m : ℕ) : Summable (mass m) := by
  have h := (summable_nat_add_iff 2).mpr
    (summable_pow_mul_exp_neg_nat_mul m (by norm_num : (0:ℝ) < 1/2))
  apply (h.mul_right (exp (1/2))).congr
  intro k
  simp only [mass,price,scale,level,Nat.cast_add,Nat.cast_ofNat,mul_assoc,← exp_add]
  ring_nf

private theorem element {x p : ℝ} {m N : ℕ} (hx : 0 ≤ x) (hp : 1 ≤ p) (hm : p ≤ m)
    (h : x ≤ level N) :
    x^p ≤ 1 + ∑ k ∈ Finset.range N, price m k * hit (level k) x := by
  have hp' := zero_le_one.trans hp
  induction N with
  | zero =>
    have hh := rpow_le_rpow hx h hp'
    simpa [level,one_rpow] using hh
  | succ N ih =>
    rw [Finset.sum_range_succ,← add_assoc]
    rcases le_or_gt x (level N) with hn|hn
    · exact le_add_of_le_of_nonneg (ih hn) (mul_nonneg (price_pos _ _).le (hit_mem _ _).1)
    have hq : price m N = (level (N+1))^m := by
      simp only [price,level,Nat.cast_add,Nat.cast_one]
      ring_nf
    rw [hit,ite_eq_left hn,mul_one,hq,← rpow_natCast]
    apply le_add_of_nonneg_of_le (add_nonneg zero_le_one (Finset.sum_nonneg
      fun _ _ => mul_nonneg (price_pos _ _).le (hit_mem _ _).1))
    exact (rpow_le_rpow hx h hp').trans (rpow_le_rpow_of_exponent_le (level_ge _) hm)

theorem layers {n m : ℕ} {p : ℝ} {Y : Table n}
    (hp : 1 ≤ p) (hm : p ≤ m) (hn : ∀ i x, 0 ≤ Y i x) (z : ℕ → ℤ) :
    ∃ N : ℕ, (∑ i : Fin n, Y i (z i.val)^p) ≤
      n + ∑ k ∈ Finset.range N, price m k*count (level k) Y z := by
  let N := ∑ i : Fin n, ⌈Y i (z i.val)⌉₊
  have h (i : Fin n) : Y i (z i.val) ≤ level N := by
    have hi : ⌈Y i (z i.val)⌉₊ ≤ N :=
      Finset.single_le_sum (f := fun j : Fin n => ⌈Y j (z j.val)⌉₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (Nat.le_ceil _).trans ((Nat.cast_le.mpr hi).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨N,?_⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    element (hn i (z i.val)) hp hm (h i)
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := Finset.univ)] at hh
  simpa [count,Finset.mul_sum] using hh


def layerCost {n : ℕ} (m : ℕ) (d : ℝ) (Y : Table n) (k : ℕ) :=
  price m k * log (partition (level k) (d*scale k) Y 0)

theorem layerCost_nonneg {n : ℕ} (m : ℕ) (d : ℝ) (Y : Table n) (k : ℕ) :
    0 ≤ layerCost m d Y k :=
  mul_nonneg (price_pos _ _).le (log_nonneg (partition_lower _ _ _ _))

theorem penalty {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (k : ℕ) :
    0 < d*scale k ∧ d*scale k ≤ 1 :=
  ⟨mul_pos hd (scale_pos k),(mul_le_of_le_one_right hd.le (scale_le _)).trans hd'⟩

theorem layers_bound {n m : ℕ} {p d ε : ℝ} {Y : Table n}
    (hp : 1 ≤ p) (hm : p ≤ m) (hn : ∀ i x, 0 ≤ Y i x) (hd : 0 < d) (hd' : d ≤ 1)
    (he : d * (∑' k, mass m k) ≤ ε) (hs : Summable (layerCost m d Y)) (z : ℕ → ℤ) (hz : z 0 = 0) :
    (∑ i : Fin n, Y i (z i.val)^p) ≤
      (n + ∑' k, layerCost m d Y k) + ε*variation n z := by
  obtain ⟨N,hN⟩ := layers hp hm hn z
  rw [add_assoc]
  refine hN.trans (add_le_add le_rfl ?_)
  have h (k : ℕ) : price m k * count (level k) Y z ≤
      layerCost m d Y k + d*mass m k*variation n z := by
    obtain ⟨hb,hb'⟩ := penalty hd hd' k
    have hv := visits hb hb' (level k) Y 0 z
    rw [hz,Int.cast_zero,sub_zero,abs_zero,zero_add] at hv
    exact (mul_le_mul_of_nonneg_left hv (price_pos _ _).le).trans_eq
      (by unfold layerCost mass; ring)
  apply (Finset.sum_le_sum (fun k _ => h k)).trans
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
  refine add_le_add (hs.sum_le_tsum _ (fun k _ => layerCost_nonneg _ _ _ _))
    (mul_le_mul_of_nonneg_right ?_ (variation_nonneg _ _))
  exact (mul_le_mul_of_nonneg_left ((mass_summable m).sum_le_tsum _
    (fun k _ => (mass_pos _ _).le)) hd.le).trans he

end
end KPZ.MarkedRows
