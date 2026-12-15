module

public import KPZ.Drift.Excursion

@[expose] public section

namespace KPZ.Drift

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T : ℝ≥0} {w : Pair}

def bands (A₀ W₀ : Curve) (C p δ : ℝ) (τ : Time) (z u : ℝ) (f : Line) : Prop :=
  ∀ j : ℕ, ∀ x : ℝ, |x-z| ≤ 4*2^j*W₀ τ →
    |f x - f z| ≤ C*(u+((2:ℝ)^j)^δ)^p*(4*2^j)*A₀ τ

private theorem price (δ : ℝ) (u : ℝ) (j : ℕ) :
    exp (-(u+((2:ℝ)^j)^δ)) ≤ exp (-u)*((2:ℝ)^(-δ))^j := by
  rw [neg_add,exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [exp_neg,← rpow_mul_natCast (by norm_num),mul_comm (-δ),
    rpow_natCast_mul (by norm_num),rpow_neg (by positivity)]
  exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr
    (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _))

def WideTail (σ : LineLaw) (A₀ W₀ : Curve) :=
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ (τ : Time) (z r u : ℝ), 1 ≤ r → 1 ≤ u →
      Except (σ : Measure Line) (C*exp (-u))
        (fun f => ∀ x : ℝ, |x-z| ≤ r*W₀ τ → |f x - f z| ≤ C*u^p*r*A₀ τ)

theorem WideTail.bands_tail (ht : WideTail σ A₀ W₀) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
      ∀ (τ : Time) (z u : ℝ), 1 ≤ u →
        Except (σ : Measure Line) (K*exp (-u)) (bands A₀ W₀ C p δ τ z u) := by
  obtain ⟨C,p,hC,hp,h⟩ := ht
  refine ⟨C,p,hC,hp,fun δ hδ => ?_⟩
  let q := (2:ℝ)^(-δ)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hδ)
  have hq'' := sub_pos.mpr hq'
  refine ⟨C*(1-q)⁻¹,by positivity,fun τ z u hu => ?_⟩
  let S (j : ℕ) := {f : Line | ¬∀ x : ℝ, |x-z| ≤ 4*2^j*W₀ τ →
    |f x-f z| ≤ C*(u+((2:ℝ)^j)^δ)^p*(4*2^j)*A₀ τ}
  have hs (j : ℕ) : (σ : Measure Line).real (S j) ≤ C*exp (-u)*q^j := by
    rw [mul_assoc]
    exact le_trans (h τ z _ _ (one_le_mul_of_one_le_of_one_le
      (by norm_num : (1:ℝ) ≤ 4) (one_le_pow₀ one_le_two))
      (hu.trans (le_add_of_nonneg_right (by positivity))))
      (mul_le_mul_of_nonneg_left (price δ u j) hC.le)
  rw [Comparison.Endpoint.Except]
  apply le_trans _ ((Fields.union_real_bound (fun j => by positivity)
    ((summable_geometric_of_lt_one hq.le hq').mul_left (C*exp (-u))) hs).trans_eq (by
      rw [tsum_mul_left,tsum_geometric_of_lt_one hq.le hq'];ring))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro f hf
  by_contra hn
  exact hf (fun j => by_contra fun he => hn (mem_iUnion.mpr ⟨j,he⟩))

def radius (b : ℝ) (x y : ℝ) := max 1 (|x-y|/b)

theorem radius_one (b x y : ℝ) : 1 ≤ radius b x y := le_max_left _ _

theorem displacement (hb : 0 < b) (x y : ℝ) :
    |x-y| ≤ radius b x y * b := (div_le_iff₀ hb).mp (le_max_right _ _)

private theorem extension (hδ : 0 < δ) (hp : 0 < p) (hu : 1 ≤ u)
    (j : ℕ) (hr : (2:ℝ)^j ≤ r) :
    (u+((2:ℝ)^j)^δ)^p * (2:ℝ)^j ≤ 2^p*u^p*r^(1+δ*p) := by
  have hr' := lt_of_lt_of_le (by positivity) hr
  have h₁ : 1 ≤ ((2:ℝ)^j)^δ := one_le_rpow (one_le_pow₀ one_le_two) hδ.le
  have h₂ : u + ((2:ℝ)^j)^δ ≤ 2*u*((2:ℝ)^j)^δ := by
    linarith only [le_mul_of_one_le_left (zero_le_one.trans h₁) hu,
      le_mul_of_one_le_right (zero_le_one.trans hu) h₁]
  have h₃ := zero_lt_one.trans_le hu
  apply le_trans (mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) h₂ hp.le)
    (by positivity))
  rw [mul_rpow (by positivity) (by positivity),mul_rpow (by norm_num : (0:ℝ) ≤ 2) h₃.le,
    ← rpow_mul (by positivity),mul_assoc (2^p*u^p),← rpow_add_one (by positivity),add_comm (δ*p)]
  gcongr

theorem bands.bound (hb : bands A₀ W₀ C p δ τ z u f)
    (hC : 0 < C) (hp : 0 < p) (hδ : 0 < δ) (hu : 1 ≤ u)
    (ha : 0 < A₀ τ) (hw : 0 < W₀ τ) (hy : |y-z| ≤ W₀ τ) (x : ℝ) :
    |f x-f y| ≤ (8*C*2^p)*u^p*(radius (W₀ τ) x y)^(1+δ*p)*A₀ τ := by
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (radius_one (W₀ τ) x y)
    (by norm_num : (1:ℝ)<2)
  have hy' := hy.trans (le_mul_of_one_le_left hw.le (one_le_mul_of_one_le_of_one_le
    (by norm_num : (1:ℝ) ≤ 4) (one_le_pow₀ (n := j) one_le_two)))
  have hx' : |x-z| ≤ 4*2^j*W₀ τ := by
    rw [pow_succ] at hj'
    have hl := (displacement hw x y).trans (mul_le_mul_of_nonneg_right hj'.le hw.le)
    linarith only [hl,hy,hy',abs_sub_le x y z,
      le_mul_of_one_le_left hw.le (one_le_pow₀ (n := j) one_le_two)]
  have h₁ := abs_sub_le (f x) (f z) (f y)
  rw [abs_sub_comm (f z)] at h₁
  apply le_trans (h₁.trans (add_le_add (hb j _ hx') (hb j _ hy')))
  have hv := mul_le_mul_of_nonneg_right (extension hδ hp hu j hj) (mul_nonneg hC.le ha.le)
  linarith only [hv]

theorem WideTail.growth (ht : WideTail σ A₀ W₀) (ha : ∀ t, 0 < A₀ t)
    (hw : ∀ t, 0 < W₀ t)
    (hη : 0 < η) :
    ∃ C p K : ℝ, 0 < C ∧ 0 < p ∧ 0 < K ∧
    ∀ (τ : Time) (z u : ℝ), 1 ≤ u →
      Except (σ : Measure Line) (K*exp (-u)) (fun f =>
        ∀ x y : ℝ, |y-z| ≤ W₀ τ →
          |f x-f y| ≤ C*u^p*(radius (W₀ τ) x y)^(1+η)*A₀ τ) := by
  obtain ⟨C,p,hC,hp,h⟩ := ht.bands_tail
  obtain ⟨K,hK,hb⟩ := h _ (div_pos hη hp)
  refine ⟨8*C*2^p,p,K,by positivity,hp,hK,fun τ z u hu => ?_⟩
  apply (hb τ z u hu).imp
  intro f hf x y hy
  simpa only [div_mul_cancel₀ _ hp.ne'] using
    hf.bound hC hp (div_pos hη hp) hu (ha τ) (hw τ) hy x

theorem growth (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (hη : 0 < η) :
    ∃ C p K : ℝ, 0 < C ∧ 0 < p ∧ 0 < K ∧
    ∀ (τ : Time) (z u : ℝ), 1 ≤ u →
      Except (σ : Measure Line) (K*exp (-u)) (fun f =>
        ∀ x y : ℝ, |y-z| ≤ W₀ τ →
          |f x-f y| ≤ C*u^p*(radius (W₀ τ) x y)^(1+η)*A₀ τ) :=
  WideTail.growth (wide_tail hρ hl) hl.height_pos hl.width_pos hη

end
end KPZ.Drift
