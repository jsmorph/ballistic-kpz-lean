module

public import KPZ.Drift.Normalized

@[expose] public section

namespace KPZ.Modulus

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set

variable {F : Passage} {ν : FieldLaw} {τ σ : Time}
  {a b c d e f g h p q r s t u v x x' y y' z α β ε η : ℝ}
  {A B C D H K L M N Q R T U X Y Z : ℝ} {i j n m : ℕ}

def left (τ : Time) : Time := ⟨τ.val/8,div_pos τ.property (by norm_num)⟩

def right (τ : Time) : Time := ⟨7*τ.val/8,
  div_pos (mul_pos (by norm_num) τ.property) (by norm_num)⟩

@[simp] theorem left_val (τ : Time) : (left τ).val = τ.val/8 := rfl
@[simp] theorem right_val (τ : Time) : (right τ).val = 7*τ.val/8 := rfl

theorem height_mono (h : τ.val ≤ σ.val) : canonicalHeight τ ≤ canonicalHeight σ :=
  rpow_le_rpow (le_of_lt τ.property) h (by norm_num)

theorem width_mono (h : τ.val ≤ σ.val) : canonicalWidth τ ≤ canonicalWidth σ :=
  rpow_le_rpow (le_of_lt τ.property) h (by norm_num)

theorem height_left (τ : Time) : canonicalHeight (left τ) = canonicalHeight τ/2 := by
  have h := canonicalHeight_pos τ
  rw [← pow_left_inj₀ (canonicalHeight_pos _).le (by positivity) (by decide : 3 ≠ 0),
    canonicalHeight_cube,div_pow,canonicalHeight_cube,left_val]
  norm_num

theorem width_left (τ : Time) : canonicalWidth (left τ) = canonicalWidth τ/4 := by
  rw [canonicalWidth_sq,canonicalWidth_sq τ,height_left,div_pow]
  norm_num

theorem width_right (τ : Time) : canonicalWidth τ/4 ≤ canonicalWidth (right τ) := by
  rw [← width_left]
  exact width_mono (by rw [left_val,right_val];linarith [show 0 < τ.val from τ.property])

theorem scales (τ : Time) : canonicalHeight τ * τ.val = (canonicalWidth τ)^2 := by
  rw [canonicalWidth_sq,← canonicalHeight_cube τ]
  ring

def observe (F : Passage) (s : ℝ) (τ : Time) (x y : ℝ) :=
  fieldAt F s (s+τ.val) (lt_add_of_pos_right s τ.property) x y

theorem split (h : Geometry F) (s : ℝ) (τ : Time) (x y : ℝ) :
    IsGreatest (range fun z => observe F s (left τ) x z +
      observe F (s+(left τ).val) (right τ) z y) (observe F s τ x y) := by
  have ht : 0 < τ.val := τ.property
  have he : s+(left τ).val + (right τ).val = s+τ.val := by rw [left_val,right_val];ring
  have hs := lt_add_of_pos_right s (left τ).property
  have hu := lt_add_of_pos_right (s+(left τ).val) (right τ).property
  have hg := h.composition _ _ _ hs hu x y
  simpa only [he,observe,fieldAt] using hg

def Shape (C p u : ℝ) (F : Passage) (s : ℝ) (τ : Time) : Prop :=
  ∀ x y v : ℝ, v = x ∨ v = y →
    |observe F s τ x y + (y-x)^2/τ.val| ≤
      (y-x)^2/τ.val/100 + C*(u+log (2+|v|/canonicalWidth τ))^p*canonicalHeight τ

theorem shape (hl : Laws.Limit ν) (hs : QuadraticShape ν) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧
      ∀ s : ℝ, ∀ τ : Time, ∀ u : ℝ, 1 ≤ u →
        Except (ν : Measure Passage) (C*exp (-u)) (fun F => Shape C p u F s τ) := by
  obtain ⟨C,p,hC,hp,h⟩ := hs (1/100) (by norm_num)
  refine ⟨C,p,hC,hp,fun s τ u hu => ?_⟩
  apply ((h τ 0 u hu).pull (hl.translations 0 s)).imp
  intro F hF x y v hv
  have he : τ.val*squareCost ((y-x)/τ.val) = (y-x)^2/τ.val := by
    have ht : 0 < τ.val := τ.property
    rw [squareCost_apply]
    field_simp
  have hw := hF x y v hv
  rw [he,one_div,inv_mul_eq_div,sub_zero] at hw
  simpa only [observe,fieldAt,shiftField,ContinuousMap.comp_apply,
    ContinuousMap.coe_mk,zero_add,add_zero,add_comm τ.val s] using hw

end
end KPZ.Modulus
