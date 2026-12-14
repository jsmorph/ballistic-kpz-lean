module

public import KPZ.Comparison.Band
public import KPZ.Comparison.Layers

@[expose] public section

namespace KPZ.Comparison

open MeasureTheory Real Penalty
noncomputable section

variable {S T : Finset Point} {ρ : Measure Bool} [IsProbabilityMeasure ρ]

def flag (b : S → Bool) (y : Point) :=
  if h : y ∈ S then b ⟨y,h⟩ else false

theorem flag_probability (ρ : Measure Bool) [IsProbabilityMeasure ρ]
    (ht : T ⊆ S) (v : Bool) :
    (copies S ρ).real {b | ∀ y ∈ T, flag b y = v} = ρ.real {v} ^ T.card := by
  let U : Finset S := T.subtype (· ∈ S)
  have he : {b : S → Bool | ∀ y ∈ T, flag b y = v} =
      (U : Set S).pi (fun _ => {v}) := by
    ext b
    rw [Set.mem_pi]
    constructor
    · intro h i hi
      have hv := h i.val (Finset.mem_subtype.mp hi)
      simpa [flag,i.prop] using hv
    intro h y hy
    have hv := h ⟨y,ht hy⟩ (Finset.mem_subtype.mpr hy)
    simpa [flag,ht hy] using hv
  have hc : U.card = T.card := by
    rw [show U = T.subtype (· ∈ S) from rfl,Finset.card_subtype,
      Finset.filter_true_of_mem (fun _ h => ht h)]
  rw [he,Measure.real,copies,Measure.pi_pi_finset,Finset.prod_const,hc,ENNReal.toReal_pow]
  rfl

def hit (S T : Finset Point) := {b : S → Bool | ∃ y ∈ T, flag b y = true}

theorem hit_probability (ht : T ⊆ S) (h : 1 ≤ ρ.real {true} * T.card) :
    1/2 ≤ (copies S ρ).real (hit S T) := by
  have he : hit S T = {b : S → Bool | ∀ y ∈ T, flag b y = false}ᶜ := by
    ext
    simp [hit]
  have hf : ({false} : Set Bool) = {true}ᶜ := by
    ext b
    cases b <;> simp
  rw [he,probReal_compl_eq_one_sub (.of_discrete),flag_probability _ ht,hf,
    probReal_compl_eq_one_sub (.of_discrete)]
  have h₁ : 1 - ρ.real {true} ≤ exp (-ρ.real {true}) := by linarith [add_one_le_exp (-ρ.real {true})]
  have h₂ := pow_le_pow_left₀ (sub_nonneg.mpr measureReal_le_one) h₁ T.card
  rw [← exp_nat_mul] at h₂
  have h₃ : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  linarith [h₂.trans ((exp_le_exp.mpr (show (T.card:ℝ) * -ρ.real {true} ≤ -1 by linarith)).trans h₃)]

omit [IsProbabilityMeasure ρ] in
theorem band_density {a b : Corner} {w s : ℝ} (hw : 1 ≤ w) (hs : 0 < s) (hu : s ≤ 1)
    (hp : s^3 ≤ 8192*ρ.real {true}*w^2)
    (hh : 2048*w ≤ s^2*(b.1-a.1)) :
    1 ≤ ρ.real {true} * (band a b s).card := by
  let H := b.1-a.1
  have hH : 0 < H := pos_of_mul_pos_right (by linarith : 0 < s^2*H) (sq_nonneg _)
  have h₁ : 32 ≤ s*H := by
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_of_le_one hs.le hu (by decide : 2 ≠ 0)) hH.le
    linarith
  have h₂ : 4 ≤ H := by linarith [mul_le_mul_of_nonneg_right hu hH.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left (band_count h₂ h₁) measureReal_nonneg)
  apply le_of_mul_le_mul_left _ (show 0 < s^3 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ 2048*w)
    hh 2) (show 0 ≤ ρ.real {true} from measureReal_nonneg)
  linarith only [h₃,hp,pow_pos hs 3]

end
end KPZ.Comparison
