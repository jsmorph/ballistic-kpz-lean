module

public import KPZ.Barrier.Savings
public import KPZ.Barrier.Endpoints

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Real Fields PressureBlocks
noncomputable section

variable {n : ℕ} {t : ℝ≥0} {r s k q R : ℝ} {x y : ℤ} {U : Set ℤ} {S : Box}

private theorem scales (hn : 1 ≤ (n:ℝ)) (hr : (n:ℝ)^(45/100:ℝ) ≤ r)
    (hk : (n:ℝ)^(0.105:ℝ) ≤ k) (hs : k*r ≤ n) :
    (n:ℝ) ≤ k*r^2 ∧ (n:ℝ)^(0.51:ℝ) ≤ k*r ∧
      √k ≤ (n:ℝ)^(0.3:ℝ) ∧ √k*(n:ℝ)^(0.501:ℝ) ≤ k*r := by
  have hn' := zero_lt_one.trans_le hn
  have hk' := (one_le_rpow hn (by norm_num)).trans hk
  have hr' := (one_le_rpow hn (by norm_num)).trans hr
  have hh := mul_le_mul hk hr (by positivity) (zero_le_one.trans hk')
  rw [← rpow_add hn'] at hh
  refine ⟨?_,(rpow_le_rpow_of_exponent_le hn (by norm_num)).trans hh,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right hh (zero_le_one.trans hr')
    have h' := mul_le_mul_of_nonneg_left hr
      (rpow_nonneg hn'.le ((0.105:ℝ)+45/100))
    rw [← rpow_add hn'] at h'
    have h₀ := rpow_le_rpow_of_exponent_le hn (by norm_num : (1:ℝ) ≤ 0.105 + 45/100 + 45/100)
    rw [rpow_one] at h₀
    rw [sq,← mul_assoc]
    exact h₀.trans (h'.trans h)
  · rw [sqrt_le_iff,← rpow_mul_natCast hn'.le]
    refine ⟨by positivity,?_⟩
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hn' (45/100))
    rw [← rpow_add hn']
    have h₀ := rpow_le_rpow_of_exponent_le hn (by norm_num :
      (1:ℝ) ≤ 0.3*((2:ℕ):ℝ)+45/100)
    rw [rpow_one] at h₀
    exact ((mul_le_mul_of_nonneg_left hr (zero_le_one.trans hk')).trans hs).trans h₀
  have h := mul_le_mul (sqrt_le_sqrt hk) hr (by positivity) (sqrt_nonneg _)
  rw [sqrt_eq_rpow,← rpow_mul hn'.le,← rpow_add hn'] at h
  have h' := (rpow_le_rpow_of_exponent_le hn (by norm_num :
    (0.501:ℝ) ≤ 0.105*(1/2)+45/100)).trans h
  exact (mul_le_mul_of_nonneg_left h' (sqrt_nonneg k)).trans_eq (by
    rw [← mul_assoc,← sq,sq_sqrt (zero_le_one.trans hk')])

private theorem saving_free {ω : Sample n} (h : ω ∉ savings n x y s) :
    ω ∉ link (block 0 n {x}) (block 0 n Set.univ) (-s) ∧
    ω ∉ link (block 0 n Set.univ) (block 0 n {y}) (-s) := by
  have hh {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n)
      (hs : slab i j ω ∈ savingEvent (j-i:ℕ) x y s) : False :=
    h (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (by omega),
      Set.mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (by omega),hij,hs⟩⟩)
  constructor
  · rintro ⟨⟨i,a⟩,⟨_,ha⟩,⟨j,b⟩,⟨hj,hb⟩,hij,hw⟩
    exact hh hij (by simpa using hj.2) (Or.inl ⟨a,ha,b,hb,hw⟩)
  rintro ⟨⟨i,a⟩,⟨_,ha⟩,⟨j,b⟩,⟨hj,hb⟩,hij,hw⟩
  exact hh hij (by simpa using hj.2) (Or.inr ⟨a,ha,b,hb,hw⟩)

private theorem cheap_passage {ω : Sample n} (hw : Coherent ω) (hd : ∀ z, FiniteDepth (slab 0 n ω) z)
    (hx : x ∈ S) (hy : y ∈ U) (hs : ω ∉ savings n x y (5000*k*r))
    (ha : AccuratePair n x y (√k*(n:ℝ)^(0.501:ℝ)) (slab 0 n ω))
    (hb : shapeCost n x y ≤ r + (n:ℝ)^(0.51:ℝ)) (hn : 1 ≤ (n:ℝ))
    (hr : (n:ℝ)^(45/100:ℝ) ≤ r) (hk : (n:ℝ)^(0.105:ℝ) ≤ k) (ht : k*r ≤ n) :
    cost S U ω ≤ 10004*k*r := by
  obtain ⟨_,he,_,he'⟩ := scales hn hr hk ht
  obtain ⟨j,hj,hj'⟩ := ha
  have hk' := (one_le_rpow hn (by norm_num)).trans hk
  have hr' := (one_le_rpow hn (by norm_num)).trans hr
  have ho : slab 0 n ω ∈ offers n {x} {y} (4*k*r) := by
    rw [offers_singleton,offer_score (hd _)]
    refine ⟨j,hj.ge,?_⟩
    linarith only [(abs_le.mp hj').2,hb,he,he',hr',le_mul_of_one_le_left (zero_le_one.trans hr') hk']
  obtain ⟨h₁,h₂⟩ := saving_free hs
  obtain ⟨D,P,hp,hx',hy',hl⟩ := passage_of_offer hw ho h₁ h₂
  rw [Set.mem_singleton_iff] at hx' hy'
  rw [show 10004*k*r = 4*k*r+2*(5000*k*r) by ring]
  exact Passage.bound ⟨D,P,hp,hx'.symm ▸ hx,hy'.symm ▸ hy,hl⟩

theorem long_bound (hR : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ r k : ℝ, (n:ℝ)^(45/100:ℝ) ≤ r →
      (n:ℝ)^(0.105:ℝ) ≤ k → k*r ≤ n →
      ∀ (S : Box) (U : Set ℤ), S ⊆ band 0 (R*n) →
      ∀ x ∈ S, ∀ y ∈ U, dist x y ≤ (n:ℝ)/4 → shapeCost n x y ≤ r + (n:ℝ)^(0.51:ℝ) →
      (grid 1 n).real {ω | 10004*k*r < cost S U ω} ≤
        (1+6*(2*R+1)) * exp (-k) := by
  have ha := cone_gaussian hR (by norm_num : (0.99:ℝ) < 1)
    (by norm_num : (1/2:ℝ) < 0.501) (by norm_num : (0.3:ℝ)+1/2 < 1)
  filter_upwards [eventually_ge_atTop 1,(tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually ha,
    polynomial_decay (by norm_num : (0:ℝ) < 0.105) zero_lt_one 16 2 0] with
    n hn ha hd r k hr hk hs S U hS x hx y hy hxy hcost
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk' := (one_le_rpow hn' (by norm_num)).trans hk
  have hr' := (one_le_rpow hn' (by norm_num)).trans hr
  obtain ⟨h₁,_,h₂,_⟩ := scales hn' hr hk hs
  have h₃ := savings_bound x y hk' (zero_lt_one.trans_le hr') h₁ hs
  have h₄ : (n+1:ℝ)^2 * (4 * exp (-(2*k))) ≤ exp (-k) := by
    rw [pow_zero,div_one,neg_one_mul] at hd
    have hh := (mul_le_mul (by nlinarith : (n+1:ℝ)^2 * 4 ≤ 16*n^2)
      (exp_monotone (neg_le_neg hk)) (exp_pos _).le (by positivity)).trans hd
    rw [show -(2*k) = -k + -k by ring,exp_add,← mul_assoc,← mul_assoc]
    exact mul_le_of_le_one_left (exp_pos _).le hh
  simp only [NNReal.coe_natCast] at ha
  specialize ha (√k) (one_le_sqrt.mpr hk') h₂
  rw [sq_sqrt (zero_le_one.trans hk')] at ha
  rw [add_mul,one_mul]
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    (add_le_add (h₃.trans h₄) ((pull_bound (slab_full n) _).trans ha)))
  apply real_mono_ae
  filter_upwards [coherent_ae 1 n,(slab_full n).quasiMeasurePreserving.ae (finite_depth _)]
    with ω hw hω hbad
  by_contra ho
  have hh := by_contra fun hf => ho (Or.inr hf)
  have hh' := hh x y (by rw [NNReal.coe_natCast]; simpa using mem_band.mp (hS hx))
    (by rw [NNReal.coe_natCast,abs_div,abs_of_pos (zero_lt_one.trans_le hn'),
          div_le_iff₀ (zero_lt_one.trans_le hn')]; unfold dist at hxy; linarith)
  exact (not_lt_of_ge (cheap_passage hw hω hx hy (fun h => ho (.inl h)) hh' hcost hn' hr hk hs)) hbad

end
end KPZ.Barrier
