module

public import KPZ.SlabGraph.PathMarks

@[expose] public section

namespace KPZ.SlabGraph

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields BoxBounds Comparison.Endpoint
noncomputable section

variable {n s : ℕ} {a b A u v C D K q δ ε : ℝ} {x y : ℤ}

open MarkedRows Resample
variable {X : Type*} {Y : (Fin n → X) → Table n} {F : (Fin n → X) → ℝ}

def allowance (q d y : ℝ) := d ^ (1/4:ℝ) * y^(q+1/4)

theorem allowance_nonneg (q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ allowance q a b := by
  unfold allowance
  positivity

private theorem linear (q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    allowance q a b ≤ a + b^((4*q+1)/3) := by
  apply (young_inequality_of_nonneg (by positivity : 0 ≤ a^(1/4:ℝ))
    (by positivity : 0 ≤ b^(q+1/4))
    (holderConjugate_iff.mpr (by norm_num) : HolderConjugate 4 (4/3))).trans
  rw [← rpow_mul ha,← rpow_mul hb,show (1/4:ℝ)*4 = 1 by norm_num,rpow_one,
    show (q+1/4)*(4/3) = (4*q+1)/3 by ring]
  linarith only [ha,rpow_nonneg hb ((4*q+1)/3)]

private theorem quadratic (q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 < v) :
    allowance q a b ^ 2 ≤ v*a + b^(4*q+1)/v := by
  have hh : (allowance q a b ^ 2)^2 = v*a * (b^(4*q+1)/v) := by
    rw [← pow_mul,allowance,mul_pow,← rpow_mul_natCast ha,← rpow_mul_natCast hb]
    norm_num
    rw [show (q+1/4)*4 = 4*q+1 by ring]
    field_simp
  have hp := sq_nonneg (v*a - b^(4*q+1)/v)
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [hh,hp,show 0 ≤ v*a * (b^(4*q+1)/v) by positivity]

def size (n : ℕ) (q u : ℝ) := (n:ℝ) + u^(2*q-2)

theorem size_pos (n : ℕ) (q : ℝ) (hu : 0 < u) : 0 < size n q u := by
  unfold size
  positivity

structure Bounds (q u K : ℝ) (Y : Table n) : Prop where
  nonneg : ∀ i x, 0 ≤ Y i x
  short : ∀ z, Route n z → (∑ i : Fin n, Y i (z i.val)) ≤ K*((n:ℝ)+u^4)
  first : ∀ z, Route n z → (∑ i : Fin n, Y i (z i.val)^((4*q+1)/3)) ≤ K*size n q u
  second : ∀ z, Route n z → (∑ i : Fin n, Y i (z i.val)^(4*q+1)) ≤
    K*size n q u*(u^(q-2))^4

structure Prices (q ε C : ℝ) (Y : (Fin n → X) → Table n) (F : (Fin n → X) → ℝ) : Prop where
  local_mark : ∀ i ω η, ω i = η i → Y ω i = Y η i
  feasible : ∀ ω, ∃ z, Route n z ∧ F ω ≤ C*∑ i : Fin n, Y ω i (z i.val)
  minimizing : ∀ ω, ∃ z, ∃ d : Fin n → ℝ, Route n z ∧ (∀ i : Fin n, 0 ≤ d i) ∧
    -(C*∑ i : Fin n, Y ω i (z i.val)) ≤ F ω ∧
    (∑ i, d i) ≤ n + F ω + ε * ∑ i : Fin n, allowance q (d i) (Y ω i (z i.val)) ∧
    ∀ i : Fin n, ∀ η, (∀ j, j ≠ i → η j = ω j) →
      F η - F ω ≤ ε*(allowance q (d i) (Y ω i (z i.val)) +
        allowance q (d i) (Y η i (z i.val)))

theorem Prices.absolute (h : Prices q ε C Y F) (hC : 0 ≤ C)
    {ω} (hb : Bounds q u K (Y ω)) : |F ω| ≤ C*K*((n:ℝ)+u^4) := by
  obtain ⟨z,hz,hu⟩ := h.feasible ω
  obtain ⟨z',_,hz',_,hl,_⟩ := h.minimizing ω
  rw [mul_assoc,abs_le]
  exact ⟨(neg_le_neg (mul_le_mul_of_nonneg_left (hb.short _ hz') hC)).trans hl,
    hu.trans (mul_le_mul_of_nonneg_left (hb.short _ hz) hC)⟩

private theorem total (h : Prices q ε C Y F) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hu : 1 ≤ u) (hq : 8 ≤ q) (he' : ε ≤ 1/2)
    {ω} (hb : Bounds q u K (Y ω)) {z} (hz : Route n z) {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hf : (∑ i, d i) ≤ n + F ω + ε * ∑ i : Fin n, allowance q (d i) (Y ω i (z i.val))) :
    (∑ i, d i) ≤ 5*C*K*size n q u := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => linear q (hd i) (hb.nonneg i (z i.val)))
  rw [Finset.sum_add_distrib] at h₁
  have h₂ := (h.absolute (zero_le_one.trans hC) hb).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (show u^4 ≤ u^(2*q-2) by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le hu (by push_cast; linarith))) (by positivity))
  have h₃ := size_pos n q (zero_lt_one.trans_le hu)
  have h₄ : K * size n q u ≤ C*K*size n q u := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hC
  have h₅ : (n:ℝ) ≤ K*size n q u := (le_add_of_nonneg_right
    (rpow_nonneg (zero_le_one.trans hu) (2*q-2))).trans (le_mul_of_one_le_left h₃.le hK)
  have h₆ := mul_le_mul_of_nonneg_right he' (Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => allowance_nonneg q (hd i) (hb.nonneg i (z i.val))))
  have h₇ := hb.first _ hz
  unfold size at *
  linarith only [h₁,h₂,h₄,h₅,h₆,hf,h₇,le_abs_self (F ω)]

private theorem squares (hC : 1 ≤ C) (hu : 1 ≤ u) {B : Table n}
    (hb : Bounds q u K B) {z} (hz : Route n z) {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i)
    (ht : (∑ i, d i) ≤ 5*C*K*size n q u) :
    (∑ i : Fin n, allowance q (d i) (B i (z i.val)) ^ 2) ≤
      6*C*K*size n q u * (u^(q-2))^2 := by
  let v := (u^(q-2))^2
  have hv : 0 < v := by unfold v; positivity
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => quadratic q (hd i) (hb.nonneg i (z i.val)) hv)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div] at h
  have h₁ : (∑ i : Fin n, B i (z i.val)^(4*q+1)) / v ≤ K*size n q u*v := by
    rw [div_le_iff₀ hv,mul_assoc _ v,show v*v = (u^(q-2))^4 by unfold v;ring]
    exact hb.second _ hz
  have h₂ : 0 ≤ K * size n q u * v :=
    le_trans (div_nonneg (Finset.sum_nonneg fun i _ =>
      rpow_nonneg (hb.nonneg i (z i.val)) _) hv.le) h₁
  change _ ≤ 6*C*K*size n q u*v
  linarith only [h,h₁,mul_le_mul_of_nonneg_left ht hv.le,le_mul_of_one_le_left h₂ hC]

def radius (n : ℕ) (q ε C K u : ℝ) :=
  5*ε*C*K*u^(q-2)*√(size n q u)

theorem Prices.changes (h : Prices q ε C Y F) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hu : 1 ≤ u) (hq : 8 ≤ q) (he' : ε ≤ 1/2) (w : Draw (Fin n) X)
    (hb : Bounds q u K (Y (pick ∅ w))) (hb' : Bounds q u K (Y (pick Finset.univ w))) :
    ∃ d : Fin n → ℝ, (∑ i, d i ^ 2) ≤ radius n q ε C K u ^ 2 ∧
      ∀ i, F (pick {i} w) - F (pick ∅ w) ≤ d i := by
  obtain ⟨z,d,hz,hd,_,hf,hi⟩ := h.minimizing (pick ∅ w)
  have ht := total h hC hK hu hq he' hb hz hd hf
  let g := fun i : Fin n => allowance q (d i) (Y (pick ∅ w) i (z i.val))
  let f := fun i : Fin n => allowance q (d i) (Y (pick Finset.univ w) i (z i.val))
  refine ⟨fun i => ε * (g i+f i),?_,fun i => ?_⟩
  · have hs : (∑ i, (g i+f i)^2) ≤ 24*C*K*size n q u * (u^(q-2))^2 := by
      have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
        show (g i+f i)^2 ≤ 2*(g i^2+f i^2) by nlinarith [sq_nonneg (g i-f i)])
      rw [← Finset.mul_sum,Finset.sum_add_distrib] at h₁
      have h₂ := squares hC hu hb hz hd ht
      have h₃ := squares hC hu hb' hz hd ht
      unfold f g at *
      linarith only [h₁,h₂,h₃]
    simp only [mul_pow,← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left hs (sq_nonneg ε)).trans
    have hu' := size_pos n q (zero_lt_one.trans_le hu)
    rw [radius,mul_pow,sq_sqrt hu'.le]
    have hk : 24*C*K ≤ 25*(C*K)^2 := by
      have hh := one_le_mul_of_one_le_of_one_le hC hK
      nlinarith only [hh,mul_le_mul_of_nonneg_left hh (zero_le_one.trans hh)]
    linarith only [mul_le_mul_of_nonneg_right hk
      (show 0 ≤ ε^2 * size n q u * (u^(q-2))^2 by positivity)]
  · have hi' := hi i (pick {i} w) (fun j hj => by simp [pick,hj])
    rw [h.local_mark i (pick {i} w) (pick Finset.univ w) (by simp [pick])] at hi'
    exact hi'

theorem bounds_tail (hA : 1 ≤ A) (hq : 8 ≤ q) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {Y : Ω → Table n}, 1 ≤ n → Marks μ Y A →
      ∀ u : ℝ, 1 ≤ u → Except μ (3*exp (-u)/n) (fun ω => Bounds q u K (Y ω)) := by
  obtain ⟨B,hB,hb⟩ := route_tail hA (le_refl 1)
  obtain ⟨C,hC,hc⟩ := route_tail hA (by linarith : 1 ≤ (4*q+1)/3)
  obtain ⟨D,hD,hd⟩ := route_tail hA (by linarith : 1 ≤ 4*q+1)
  let K := B+C+D
  have hK : 1 ≤ K := by unfold K; linarith
  refine ⟨K,hK,?_⟩
  intro n Ω _ μ _ Y hn h u hu
  have hu' := zero_lt_one.trans_le hu
  apply (((hb hn h u hu).and ((hc hn h u hu).and (hd hn h u hu))).mono
    (d := 3*exp (-u)/n) (by ring_nf; exact le_rfl)).imp
  rintro ω ⟨h₁,h₂,h₃⟩
  refine ⟨h.nonneg ω,fun z hz => ?_,fun z hz => ?_,fun z hz => ?_⟩
  · have hh := h₁ z hz
    norm_num at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith) (by positivity))
  · apply (h₂ z hz).trans
    exact mul_le_mul (by unfold K; linarith) (add_le_add le_rfl
      (rpow_le_rpow_of_exponent_le hu (by linarith))) (by positivity) (zero_le_one.trans hK)
  · apply (h₃ z hz).trans
    rw [mul_assoc]
    apply mul_le_mul (by unfold K; linarith) _ (by positivity) (zero_le_one.trans hK)
    rw [size,add_mul]
    apply add_le_add (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (one_le_rpow hu (by linarith))))
    rw [← rpow_mul_natCast hu'.le,← rpow_add hu']
    exact rpow_le_rpow_of_exponent_le hu (by push_cast; linarith)

end

end KPZ.SlabGraph
