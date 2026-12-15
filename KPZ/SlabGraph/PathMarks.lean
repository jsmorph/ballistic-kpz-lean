module

public import KPZ.MarkedRows.Theorem
public import KPZ.BoxBounds.Rapid

@[expose] public section

namespace KPZ.SlabGraph

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields BoxBounds Comparison.Endpoint
noncomputable section

variable {n s : ℕ} {a b A u v C D K q δ ε : ℝ} {x y : ℤ}

open MarkedRows
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → Table n} {p r : ℝ}

structure Route (n : ℕ) (z : ℕ → ℤ) : Prop where
  start : z 0 = 0
  step : ∀ i < n, |(z (i+1):ℝ)-z i| ≤ 2

theorem Route.distance {z : ℕ → ℤ} (hz : Route n z) :
    ∀ i, i ≤ n → |(z i:ℝ)| ≤ 2*i := by
  intro i
  induction i with
  | zero => simp [hz.start]
  | succ i ih =>
    intro h
    rw [Nat.cast_succ]
    linarith [ih (by omega),hz.step i h,abs_sub_abs_le_abs_sub (z (i+1):ℝ) (z i)]

theorem Route.variation {z : ℕ → ℤ} (hz : Route n z) : variation n z ≤ 2*n := by
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hz.step i.val i.isLt)).trans_eq
    (by simp [mul_comm])

structure Marks (μ : Measure Ω) (Y : Ω → Table n) (A : ℝ) : Prop where
  measurable : Measurable Y
  nonneg : ∀ ω i x, 0 ≤ Y ω i x
  tail : ∀ i x, ∀ r : ℝ, 1 ≤ r → μ.real {ω | r < Y ω i x} ≤ A * exp (-r)
  indep : iIndepFun (fun i ω x => Y ω i x) μ

private theorem small_count (hA : 0 ≤ A) (h : Marks μ Y A) (k : ℕ) (r : ℝ) :
    Except μ (exp (-r)) fun ω =>
      log (MarkedRows.partition (level k) (scale k) (Y ω) 0) ≤
        4*exp 1*A*n*scale k + r := by
  let c := 4*exp 1*A*n*scale k
  have hs := scale_pos k
  have hh : Rare μ Y (level k) (A*exp (-(level k))) :=
    ⟨h.measurable,fun i x => h.tail i x _ (level_ge k),h.indep⟩
  obtain ⟨hi,he⟩ := hh.partition_mean hs (scale_le k) (by positivity) 0
  have ha : (1+4*exp 1/scale k*(A*exp (-(level k))))^n ≤ exp c := by
    have hm : exp (-(level k)) = scale k ^ 2 := by
      unfold scale
      rw [sq,← exp_add,add_halves]
    rw [hm,show 4*exp 1/scale k*(A*scale k ^ 2) = 4*exp 1*A*scale k by field_simp,
      show c = n*(4*exp 1*A*scale k) by unfold c;ring,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact add_one_le_exp _) _
  apply le_trans (b := μ.real {ω | exp (c+r) ≤
      MarkedRows.partition (level k) (scale k) (Y ω) 0}) ?_
  · apply le_of_mul_le_mul_left _ (exp_pos (c+r))
    rw [← exp_add,add_neg_cancel_right]
    exact (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => zero_le_one.trans (MarkedRows.partition_lower _ _ _ _)) hi _).trans (he.trans ha)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  exact le_of_not_gt fun e => hω ((log_le_iff_le_exp
    (zero_lt_one.trans_le (MarkedRows.partition_lower _ _ _ _))).mpr (le_of_lt e))

private theorem marked_route {z : ℕ → ℤ} {V : Table n} (hz : Route n z)
    (hA : 0 ≤ A) (hV : ∀ i x, 0 ≤ V i x) (hr : 1 ≤ r)
    (hv : ∀ i, V i (z i.val) ≤ 2*r)
    (hh : ∀ k ∈ Finset.range ⌈2*r⌉₊,
      log (MarkedRows.partition (level k) (scale k) V 0) ≤ 4*exp 1*A*n*scale k + 2*r)
    (hp : 1 ≤ p) :
    (∑ i : Fin n, V i (z i.val) ^ p) ≤
      (1+(4*exp 1*A+2)*(∑' k, mass ⌈p⌉₊ k))*n + 6*5^⌈p⌉₊*r^(p+3) := by
  let m := ⌈p⌉₊
  let L := ⌈2*r⌉₊
  let D := 4*exp 1*A+2
  have hD : 0 ≤ D := by unfold D; positivity
  have hr' := zero_lt_one.trans_le hr
  obtain ⟨N,hN⟩ := layers hp (Nat.le_ceil p) hV z
  have h (k : ℕ) : price m k * MarkedRows.count (level k) V z ≤
      mass m k * (D*n) + (if k ∈ Finset.range L then (5*r)^m*(2*r) else 0) := by
    split
    next hk =>
      have hc := visits (scale_pos k) (scale_le k) (level k) V 0 z
      rw [hz.start,Int.cast_zero,sub_zero,abs_zero,zero_add] at hc
      have he : MarkedRows.count (level k) V z ≤ scale k * (D*n) + 2*r := by
        unfold D
        linarith only [hc,hh k hk,mul_le_mul_of_nonneg_left hz.variation (scale_pos k).le]
      have hl : (k:ℝ) < 2*r := Nat.lt_ceil.mp (Finset.mem_range.mp hk)
      have hp' : price m k ≤ (5*r)^m :=
        pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ k+2) (by linarith) _
      apply (mul_le_mul_of_nonneg_left he (price_pos m k).le).trans
      rw [mul_add,← mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hp' (by positivity))
    next hk =>
      have hl : 2*r ≤ k := Nat.ceil_le.mp (le_of_not_gt (mt Finset.mem_range.mpr hk))
      have hc : MarkedRows.count (level k) V z = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact ite_eq_right (not_lt.mpr ((hv i).trans (hl.trans (le_add_of_nonneg_right zero_le_one))))
      rw [hc,mul_zero,add_zero]
      exact mul_nonneg (mass_pos m k).le (by positivity)
  apply hN.trans
  have hh' := Finset.sum_le_sum (s := Finset.range N) (fun k _ => h k)
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_filter] at hh'
  have hl : (L:ℝ) ≤ 3*r := by
    have hi := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*r)
    unfold L
    linarith
  have h₁ := mul_le_mul_of_nonneg_right ((mass_summable m).sum_le_tsum (Finset.range N)
    (fun k _ => (mass_pos m k).le)) (by positivity : 0 ≤ D*n)
  have h₂ : (∑ _ ∈ (Finset.range N).filter (· ∈ Finset.range L), (5*r)^m*(2*r)) ≤
      6*5^m*r^(p+3) := by
    apply le_trans (b := ∑ _k ∈ Finset.range L, (5*r)^m*(2*r))
      (Finset.sum_le_sum_of_subset_of_nonneg (fun _ h => (Finset.mem_filter.mp h).2)
        (fun _ _ _ => by positivity))
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]
    apply (mul_le_mul_of_nonneg_right hl (by positivity)).trans
    have ht : (m:ℝ) ≤ p+1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ p)).le
    have hu := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hr (by linarith : (m:ℝ)+2 ≤ p+3))
      (by positivity : (0:ℝ) ≤ 6*5^m)
    rw [rpow_add hr',rpow_natCast,Real.rpow_two] at hu
    rw [mul_pow]
    linarith only [hu]
  apply (add_le_add le_rfl (hh'.trans (add_le_add h₁ h₂))).trans_eq
  change _ = (1+D*(∑' k, mass m k))*n + 6*5^m*r^(p+3)
  ring

private theorem envelope (hp : 1 ≤ p) (hA : 1 ≤ A) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 1 ≤ u →
      ∃ r : ℝ, u ≤ r ∧ r^(p+3) ≤ D*(n+u^(p+3)) ∧
        5*A*(n:ℝ)^2*exp (-(2*r)) ≤ exp (-u) := by
  have hp' : 0 < p+3 := by linarith
  let b := 1/(p+3)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1:ℝ)).and
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*(p+3)) 1 one_pos).const_mul
        (5*A) |>.eventually_lt_const (by simp : 5*A*0 < 1)))
  let J := max 1 K
  have hJ : 1 ≤ J := le_max_left _ _
  have hD := one_le_rpow hJ hp'.le
  refine ⟨J^(p+3),hD,?_⟩
  intro n hn u hu
  let r := max (max J u) ((n:ℝ)^b)
  have hr₁ : J ≤ r := (le_max_left _ _).trans (le_max_left _ _)
  have hr₂ : u ≤ r := (le_max_right _ _).trans (le_max_left _ _)
  have hr₃ : (n:ℝ)^b ≤ r := le_max_right _ _
  have hr := zero_lt_one.trans_le (hu.trans hr₂)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : ((n:ℝ)^b)^(p+3) = n := by
    rw [← rpow_mul (by positivity),show b*(p+3)=1 from div_mul_cancel₀ _ hp'.ne',rpow_one]
  refine ⟨r,hr₂,?_,?_⟩
  · have ht : 1 ≤ (n:ℝ)+u^(p+3) := hn'.trans (le_add_of_nonneg_right (by positivity))
    rcases max_choice (max J u) ((n:ℝ)^b) with h|h
    · rw [show r = max J u from h]
      rcases max_choice J u with h|h
      · rw [h]; exact le_mul_of_one_le_right (by positivity) ht
      rw [h]
      exact (le_add_of_nonneg_left (Nat.cast_nonneg n)).trans
        (le_mul_of_one_le_left (zero_le_one.trans ht) hD)
    rw [show r = (n:ℝ)^b from h,he]
    exact (le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_left (zero_le_one.trans ht) hD)
  have hc := (hK r ((le_max_right _ _).trans hr₁)).2
  simp only [neg_mul,one_mul] at hc
  have hh : (n:ℝ) ≤ r^(p+3) := he.symm.le.trans (rpow_le_rpow (by positivity) hr₃ hp'.le)
  have ha : (n:ℝ)^2 ≤ r^(2*(p+3)) := by
    rw [mul_comm (2:ℝ),rpow_mul hr.le,Real.rpow_two]
    gcongr
  rw [show -(2*r) = -r + -r by ring,exp_add,← mul_assoc]
  apply le_trans (b := 1*exp (-u)) _ (one_mul _).le
  apply mul_le_mul _ (exp_le_exp.mpr (neg_le_neg hr₂)) (exp_pos _).le zero_le_one
  rw [mul_assoc]
  exact le_trans (by gcongr) hc.le

private theorem initial_tail (hA : 1 ≤ A) (hp : 1 ≤ p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {Y : Ω → Table n}, 1 ≤ n → Marks μ Y A →
      ∀ u : ℝ, 1 ≤ u → Except μ (4*exp (-u)) fun ω =>
        ∀ z, Route n z → (∑ i : Fin n, Y ω i (z i.val) ^ p) ≤ C*(n+u^(p+3)) := by
  obtain ⟨D,hD,hd⟩ := envelope hp hA
  let m := ⌈p⌉₊
  let B := 1+(4*exp 1*A+2)*(∑' k, mass m k)
  have hB : 1 ≤ B := le_add_of_nonneg_right
    (mul_nonneg (by positivity) (tsum_nonneg fun k => (mass_pos _ _).le))
  refine ⟨B + 6*5^m*D,hB.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  intro n Ω _ μ _ Y hn h u hu
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨r,hr,hr₁,hr₂⟩ := hd n hn u hu
  have hr' := hu.trans hr
  have hA' := zero_le_one.trans hA
  have he (i : Fin n) (_ : i ∈ Finset.univ) (x : ℤ) (_ : x ∈ band 0 (2*n)) :
      Except μ (A*exp (-(2*r))) (fun ω => Y ω i x ≤ 2*r) := by
    simpa only [Comparison.Endpoint.Except,not_le] using h.tail i x (2*r) (by linarith)
  have hm := (Drift.all_except (fun i hi => Drift.all_except (he i hi))).mono
    (d := exp (-u)) (by
      rw [Finset.card_univ,Fintype.card_fin]
      have hcard : ((band 0 (2*n)).card:ℝ) ≤ 5*n :=
        (card_band _ (by positivity)).trans (by linarith)
      apply le_trans _ hr₂
      calc _ ≤ (n:ℝ) * (5*n * (A*exp (-(2*r)))) := by gcongr
           _ = _ := by ring)
  have hk := (Drift.all_except (fun k (_ : k ∈ Finset.range ⌈2*r⌉₊) =>
    small_count hA' h k (2*r))).mono (d := 3*exp (-u)) (by
      rw [Finset.card_range]
      have h₁ : (⌈2*r⌉₊:ℝ) ≤ 3*exp r := by
        linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*r),add_one_le_exp r]
      apply (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans
      rw [mul_assoc,← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num))
  apply ((hm.and hk).mono (d := 4*exp (-u)) (by linarith)).imp
  rintro ω ⟨hω,hω'⟩ z hz
  have hv (i : Fin n) : Y ω i (z i.val) ≤ 2*r := by
    apply hω _ (Finset.mem_univ _)
    rw [mem_band,sub_zero]
    exact (hz.distance i.val i.isLt.le).trans (by gcongr; exact i.isLt.le)
  apply (marked_route hz hA' (h.nonneg ω) hr' hv hω' hp).trans
  rw [add_mul B]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (zero_le_one.trans hB))
    (by rw [mul_assoc _ D]; exact mul_le_mul_of_nonneg_left hr₁ (by positivity))

theorem route_tail (hA : 1 ≤ A) (hp : 1 ≤ p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {Y : Ω → Table n}, 1 ≤ n → Marks μ Y A →
      ∀ u : ℝ, 1 ≤ u → Except μ (exp (-u)/n) fun ω =>
        ∀ z, Route n z → (∑ i : Fin n, Y ω i (z i.val) ^ p) ≤ C*(n+u^(p+3)) := by
  obtain ⟨C,hC,hc⟩ := initial_tail hA hp
  obtain ⟨D,hD,hd⟩ := envelope hp hA
  refine ⟨C * (1+2^(p+3)*D),one_le_mul_of_one_le_of_one_le hC
    (le_add_of_nonneg_right (by positivity)),?_⟩
  intro n Ω _ μ _ Y hn h u hu
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨r,hr,hr₁,hr₂⟩ := hd n hn u hu
  have hr' := zero_lt_one.trans_le (hu.trans hr)
  apply ((hc hn h (2*r) (by linarith)).mono (d := exp (-u)/n) ?_).imp
  · intro ω hω z hz
    apply (hω z hz).trans
    rw [mul_assoc C,mul_rpow (by norm_num) hr'.le,add_mul,one_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (le_add_of_nonneg_right (by positivity))
      (mul_le_mul_of_nonneg_left hr₁ (by positivity))
  rw [le_div_iff₀' (by positivity : (0:ℝ) < n),← mul_assoc]
  apply le_trans _ hr₂
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_right hA (sq_nonneg (n:ℝ))]

end

end KPZ.SlabGraph
