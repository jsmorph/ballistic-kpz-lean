module

public import KPZ.EnvelopeMarks.Cheap
public import KPZ.Range.DiscrepancyMark

@[expose] public section

namespace KPZ.EnvelopeMarks

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier Centered
noncomputable section

variable {t s : ℝ≥0} {x y : ℤ} {n : ℕ} {ξ q p δ L u a : ℝ}

open Fields.Contact Range

variable {α η ρ r K D : ℝ} {ω : Slice}

def Tests (t : ℝ≥0) (η K p r δ u : ℝ) (n : ℕ) (ω : Slice) : Prop :=
  ∀ k : Fin n, adjust r u (k.val+2) ≤ (t:ℝ)^δ →
    StrongPair t (k.val+2) (K*adjust r u (k.val+2)^p) η ω

theorem test_tail (hK : 1 ≤ K) (hr : 1 ≤ r) (hu : 1 ≤ u) (n : ℕ)
    (h : ∀ D v : ℝ, 1 ≤ D → 1 ≤ v → v ≤ (t:ℝ)^δ →
      (clocks t).real {ω | ¬ StrongPair t D (K*v^p) η ω} ≤ K*D^r*exp (-v)) :
    (clocks t).real {ω | ¬ Tests t η K p r δ u n ω} ≤ K*exp (-u) := by
  let E := fun k : Fin n =>
    {ω | ¬ (adjust r u (k.val+2) ≤ (t:ℝ)^δ →
      StrongPair t (k.val+2) (K*adjust r u (k.val+2)^p) η ω)}
  have he (k : Fin n) :
      (clocks t).real (E k) ≤ K*exp (-u)*(1/((k.val:ℝ)+2)^2) := by
    have hk : 1 ≤ (k.val:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
    have h₁ : 1 ≤ adjust r u (k.val+2) :=
      hu.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (log_nonneg hk)))
    by_cases ha : adjust r u (k.val+2) ≤ (t:ℝ)^δ
    · simpa only [E,ha,true_implies] using
        (h _ _ hk h₁ ha).trans_eq (adjusted_tail (by positivity))
    simp only [E,ha,false_implies,not_true_eq_false,Set.ofPred_false,measureReal_empty]
    positivity
  apply le_trans _ ((measureReal_iUnion_fintype_le E).trans
    ((Finset.sum_le_sum (fun i _ => he i)).trans ?_))
  · exact measureReal_mono fun _ h' => Set.mem_iUnion.mpr (not_forall.mp h')
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by positivity) (reciprocal_sum n)

def cutoff (α : ℝ) (t : ℝ≥0) :=
  ⌊2 * ratio α t + speed*t/beta t⌋₊ + 1

theorem Rates.cover (h : Rates α ξ) (ht : 1 ≤ t) (hw : 1 ≤ spatialWidth t)
    (hw' : Centered.Wide t) (hx : |(x:ℝ)| ≤ radius α t) (hy : |(y:ℝ)-x| ≤ t/2) :
    ∃ k : Fin (cutoff α t),
      |(x:ℝ)| ≤ (k.val+2)*spatialWidth t ∧ |(y:ℝ)| ≤ (k.val+2)*spatialWidth t ∧
      k.val+2 ≤ 2*ratio α t*(2+B t (y-x)/realScale α t) := by
  let D := 2*ratio α t+B t (y-x)/beta t
  have hr := h.ratio_one ht
  have hb := beta_pos t
  have hd := div_nonneg (B_nonneg t (y-x)) hb.le
  have hd' : 0 ≤ D := by unfold D;linarith
  have hk : ⌊D⌋₊ < cutoff α t :=
    Nat.lt_succ_iff.mpr (Nat.floor_mono (add_le_add le_rfl
      (div_le_div_of_nonneg_right (B_upper _ _) hb.le)))
  refine ⟨⟨⌊D⌋₊,hk⟩,?_⟩
  have hw₀ := zero_lt_one.trans_le hw
  have he := Nat.lt_floor_add_one D
  have hh := Nat.floor_le hd'
  unfold D at he hh
  have hx' := hx.trans (h.start ht hw)
  have hy' := hw' t le_rfl (y-x) (by rwa [Int.cast_sub])
  rw [Int.cast_sub] at hy'
  have hv : |(y:ℝ)-x| ≤ (B t (y-x)/beta t+1)*spatialWidth t :=
    (div_le_iff₀ hw₀).mp (by linarith)
  have h₀ := h.relative_le ht (y-x)
  rw [relative,mul_add,mul_one] at h₀
  have h₁ := mul_nonneg (zero_le_one.trans hr)
    (div_nonneg (B_nonneg t (y-x)) (realScale_pos α t).le)
  refine ⟨hx'.trans (mul_le_mul_of_nonneg_right (by dsimp;linarith) hw₀.le),?_,?_⟩
  · dsimp
    linarith only [hx',hv,abs_sub_abs_le_abs_sub (y:ℝ) x,mul_le_mul_of_nonneg_right he.le hw₀.le]
  · dsimp
    linarith only [hh,hr,h₀,h₁]

def multiplier (r p ρ : ℝ) := (1+(r+2)*(2+1/(ρ/p)))^p

theorem multiplier_pos (hr : 1 ≤ r) (hp : 1 ≤ p) (hρ : 0 < ρ) :
    0 < multiplier r p ρ := by unfold multiplier;positivity

theorem Rates.adjust (h : Rates α ξ) (ht : 1 ≤ t) (hr : 1 ≤ r) (hp : 1 ≤ p)
    (hρ : 0 < ρ) (hu : 1 ≤ u) (hd : 1 ≤ D)
    (he : D ≤ 2*ratio α t*(2+B t x/realScale α t)) :
    (Range.adjust r u D)^p ≤ multiplier r p ρ * (u+charge α t x)^p * ratio α t^ρ := by
  have hr' := zero_lt_one.trans_le hr
  have hp' := zero_lt_one.trans_le hp
  have h₁ := h.ratio_one ht
  have h₂ := zero_lt_one.trans_le h₁
  have h₃ := charge_nonneg α t x
  have h₄ := div_pos hρ hp'
  let z := ratio α t ^ (ρ/p)
  let w := u+charge α t x
  have hz : 1 ≤ z := one_le_rpow h₁ h₄.le
  have hw : 1 ≤ w := hu.trans (le_add_of_nonneg_right h₃)
  have h₅ : log D ≤ 1+z/(ρ/p)+charge α t x := by
    apply (log_le_log (zero_lt_one.trans_le hd) he).trans
    have ha := div_nonneg (B_nonneg t x) (realScale_pos α t).le
    rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) h₂.ne']
    exact add_le_add (add_le_add (by linarith [log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)])
      (log_le_rpow_div h₂.le h₄)) le_rfl
  have h₆ : u ≤ w*z := (show u ≤ w from le_add_of_nonneg_right h₃).trans
    (le_mul_of_one_le_right (zero_le_one.trans hw) hz)
  have h₇ : log D ≤ (2+1/(ρ/p))*(w*z) := by
    have hj := le_mul_of_one_le_left (zero_le_one.trans hz) hw
    have hi := le_mul_of_one_le_right (zero_le_one.trans hw) hz
    have hh := div_le_div_of_nonneg_right hj h₄.le
    rw [add_mul,one_div,inv_mul_eq_div]
    apply h₅.trans
    change u + charge α t x ≤ w*z at hi
    linarith only [hi,hh,hu,h₃]
  have h₈ : 0 ≤ Range.adjust r u D :=
    add_nonneg (zero_le_one.trans hu) (mul_nonneg (by positivity) (log_nonneg hd))
  refine le_trans (rpow_le_rpow h₈ (add_le_add h₆ (mul_le_mul_of_nonneg_left
    h₇ (by positivity : 0 ≤ r+2))) hp'.le) ?_
  rw [← mul_assoc (r+2),←one_add_mul,mul_rpow (by positivity) (by positivity),
    mul_rpow (zero_le_one.trans hw) (zero_le_one.trans hz)]
  unfold z
  rw [←rpow_mul h₂.le,div_mul_cancel₀ _ hp'.ne']
  exact le_of_eq (by unfold multiplier w;ring)

end
end KPZ.EnvelopeMarks
