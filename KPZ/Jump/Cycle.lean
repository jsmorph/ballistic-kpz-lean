module

public import KPZ.Jump.Currents

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

def leftJump (σ : LineLaw) (ν : FieldLaw) (τ : Time) (a b p : ℝ) :=
  ∫ w, atom 0 p (gain τ (Drift.segment a b p) a w) ∂(σ.prod ν : Measure Pair)

def middleJump (σ : LineLaw) (ν : FieldLaw) (τ : Time) (a b c p q : ℝ) :=
  ∫ w, atom p q (gain τ (slope a b c p q) b w) ∂(σ.prod ν : Measure Pair)

def rightJump (σ : LineLaw) (ν : FieldLaw) (τ : Time) (b c q : ℝ) :=
  ∫ w, atom q 0 (gain τ (Drift.segment b c q) c w) ∂(σ.prod ν : Measure Pair)

def cycle (τ : Time) (a b c p q : ℝ) (w : Pair) :=
  atom 0 p (gain τ (Drift.segment a b p) a w) *
    atom p q (gain τ (slope a b c p q) b w) *
    atom q 0 (gain τ (Drift.segment b c q) c w)

theorem cycle_test (τ : Time) (a b c : ℝ) (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    Test (exp 3) (cycle τ a b c p q) := by
  have h₁ := (atom_test (by norm_num : |(0:ℝ)| ≤ 1) hp).comp
    (measurable_gain τ (Drift.segment a b p) a)
  have h₂ := (atom_test hp hq).comp (measurable_gain τ (slope a b c p q) b)
  have h₃ := (atom_test hq (by norm_num : |(0:ℝ)| ≤ 1)).comp
    (measurable_gain τ (Drift.segment b c q) c)
  refine ⟨(h₁.measurable.mul h₂.measurable).mul h₃.measurable,fun w => ?_⟩
  rw [cycle,abs_mul,abs_mul]
  have ht := mul_le_mul (mul_le_mul (h₁.bound w) (h₂.bound w) (abs_nonneg _) (exp_pos _).le)
    (h₃.bound w) (abs_nonneg _) (by positivity)
  rw [← exp_add,← exp_add,show (1:ℝ)+1+1=3 by norm_num] at ht
  exact ht

theorem Uniform.unclipped (h : Uniform σ ν τ d δ K) (a b c : ℝ) :
    Except (σ.prod ν : Measure Pair) ((2*δ)^2) (Unclipped τ a b c) := by
  apply (((h.nearby a).and ((h.nearby b).and (h.nearby c))).mono
    (show δ^2+(δ^2+δ^2) ≤ (2*δ)^2 by nlinarith [sq_nonneg δ])).imp
  exact fun _ hw => ⟨(hw.1 _ zero_lip).1,(hw.2.1 _ zero_lip).1,(hw.2.2 _ zero_lip).1⟩

@[simp] theorem gain_add (τ : Time) (g : Line) (a : ℝ) (w : Pair) :
    gain τ 0 a (addDrift g w) = gain τ g a w := by simp [gain,addDrift]

theorem Uniform.mass (h : Uniform σ ν τ d δ K) (hd : δ ≤ 1)
    (ha : b-a = d) (hb : c-b = d) (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    |(∫ w, cycle τ a b c p q w ∂(σ.prod ν : Measure Pair)) - 1| ≤
      (4*exp 3 + 2*densityCost)*δ := by
  have hab := sub_pos.mp (ha.symm ▸ h.length : 0 < b-a)
  have hbc := sub_pos.mp (hb.symm ▸ h.length : 0 < c-b)
  have hi := clipped_mass h.normal hab hbc (ha.le.trans h.short) (hb.le.trans h.short)
    hp hq (mul_nonneg (by norm_num) h.error.le) (h.unclipped a b c)
  have hm := (cycle_test τ a b c hp hq).difference
    ((triple_test τ a b c hp hq).comp (continuous_addDrift (slope a b c p q)).measurable)
    (exp_pos _).le ((h.nearby a).and (h.nearby c)) (fun w hw => by
      simp only [cycle,triple,Function.comp_apply,gain_add,hw.1.first ha hbc.le hp hq,
        hw.2.last hab.le hb hp hq])
  refine (abs_sub_le _ _ _).trans ((add_le_add hm hi).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_left (pow_le_of_le_one h.error.le hd (by decide : 2 ≠ 0))
    (exp_pos 3).le]

private theorem apart_three (ha : b-a = d) (hb : c-b = d) (hd : 0 < d) :
    Apart d ![a,b,c] ![a,b,c] := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
  fin_cases i <;> fin_cases j <;> simp at hij h₁ h₂ h₃ h₄ <;> linarith

def cycleCost := cost (exp 1) 3*3*(1+1) + 4*exp 3 + 2*densityCost

theorem cycleCost_pos : 0 < cycleCost := by
  have hc := cost_pos (exp_pos 1) 3
  have hd := densityCost_pos
  unfold cycleCost
  positivity

theorem Uniform.cycle (h : Uniform σ ν τ d δ K) (hd : δ ≤ 1)
    (ha : b-a = d) (hb : c-b = d) (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    |leftJump σ ν τ a b p * middleJump σ ν τ a b c p q * rightJump σ ν τ b c q - 1| ≤
      cycleCost * δ := by
  let g : Fin 3 → Line := ![Drift.segment a b p,slope a b c p q,Drift.segment b c q]
  let φ : Fin 3 → Observation → ℝ :=
    ![fun x => atom 0 p x.1,fun x => atom p q x.1,fun x => atom q 0 x.1]
  have hg (i : Fin 3) : LipschitzWith 2 (g i) := by
    fin_cases i
    · exact segment_lipschitz _ _ (hp.trans (by norm_num))
    · exact slope_lip _ _ _ hp hq
    exact segment_lipschitz _ _ (hq.trans (by norm_num))
  have hφ (i : Fin 3) : Test (exp 1) (φ i) := by
    fin_cases i
    · exact (atom_test (by norm_num) hp).comp measurable_fst
    · exact (atom_test hp hq).comp measurable_fst
    exact (atom_test hq (by norm_num)).comp measurable_fst
  have he := h.product 1 le_rfl (Fin 3) ![a,b,c] ![a,b,c] (fun _ => le_rfl)
    (fun _ => le_add_of_nonneg_right (mul_nonneg zero_le_one (canonicalWidth_pos _).le))
    (apart_three ha hb h.length) g hg (exp 1) (one_le_exp_iff.mpr zero_le_one) φ hφ
  simp only [Fin.prod_univ_three,Fintype.card_fin,Nat.cast_ofNat] at he
  rw [abs_sub_comm] at he
  refine (abs_sub_le _ _ _).trans ((add_le_add he (h.mass hd ha hb hp hq)).trans ?_)
  have hc := cost_pos (exp_pos 1) 3
  unfold cycleCost
  nlinarith only [mul_le_mul_of_nonneg_left (pow_le_of_le_one h.error.le hd (by decide : 2 ≠ 0)) hc.le]

end
end KPZ.Jump
