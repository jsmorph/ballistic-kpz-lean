module

public import KPZ.Jump.Control.Reflection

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

theorem gap_tail (h : Brownian.Law σ 2) (a u : ℝ) (hd : 0 < d) :
    (σ : Measure Line).real (up a (√d*u) (a+d)) ≤ exp 1 * exp (-u) := by
  have hg := gap_law h (show a ≤ a+d by linarith)
  have hi : Integrable (fun f => exp ((√d)⁻¹ * Drift.gap a (a+d) f)) (σ : Measure Line) :=
    hg.integrable_comp_of_integrable (integrable_exp_mul_gaussianReal _)
  have he := measure_ge_le_exp_mul_mgf (√d*u) (inv_nonneg.mpr (sqrt_nonneg d)) hi
  rw [mgf_gaussianReal hg.hasLaw,NNReal.coe_mul,NNReal.coe_ofNat,add_sub_cancel_left,
    coe_toNNReal _ hd.le,neg_mul,← mul_assoc,inv_mul_cancel₀ (sqrt_pos.mpr hd).ne',one_mul,
    inv_pow,sq_sqrt hd.le,zero_mul,zero_add,
    show 2*d*d⁻¹/2 = (1:ℝ) by field_simp,mul_comm (exp (-u))] at he
  apply le_trans _ he
  exact measureReal_mono (fun f hf => le_of_lt (show √d*u < f (a+d) - f a from hf)) (measure_ne_top _ _)

theorem local_oscillation (h : Brownian.Law σ 2) (a u : ℝ) (hd : 0 < d) :
    Except (σ : Measure Line) (4*exp 1*exp (-u))
      (fun f => ∀ x ∈ Icc a (a+d), |f x - f a| ≤ √d*u) := by
  let S := ⋃ x ∈ Icc a (a+d), up a (√d*u) x
  have he : (σ : Measure Line).real S ≤ 2*(exp 1 * exp (-u)) :=
    (reflection h _ _ _).trans (mul_le_mul_of_nonneg_left (gap_tail h _ _ hd) (by norm_num))
  have hh : Except (σ : Measure Line) (2*(exp 1 * exp (-u)))
      (fun f => ∀ x ∈ Icc a (a+d), f x - f a ≤ √d*u) := by
    apply le_trans _ he
    apply measureReal_mono _ (measure_ne_top _ _)
    intro f hf
    change ¬∀ x ∈ Icc a (a+d), f x - f a ≤ √d*u at hf
    push Not at hf
    obtain ⟨x,hx,he⟩ := hf
    exact mem_biUnion hx he
  apply ((hh.and (hh.pull (Flat.neg_law h))).mono (le_of_eq (by ring))).imp
  intro f hf x hx
  have hw := hf.2 x hx
  rw [ContinuousMap.neg_apply,ContinuousMap.neg_apply] at hw
  exact abs_le.mpr ⟨by linarith,hf.1 x hx⟩

def Osc (M d δ : ℝ) (f : Line) :=
  ∀ x y : ℝ, |x| ≤ M → |y| ≤ M → |x-y| ≤ 20*d → |f x - f y| ≤ δ

theorem closed_osc (M d δ : ℝ) : IsClosed {f | Osc M d δ f} := by
  simp only [Osc,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le
      ((continuous_eval_const _).sub (continuous_eval_const _)).abs continuous_const

@[simp] theorem osc_rebase (M d δ : ℝ) (f : Line) (x : ℝ) :
    Osc M d δ (rebase f x) ↔ Osc M d δ f := by simp [Osc,rebase_apply]

theorem grid_cover (hd : 0 < d) (hx : |x| ≤ M) :
    ∃ i ∈ Finset.range (count M d), -M+i*d ≤ x ∧ x ≤ -M+i*d+d := by
  let i := ⌊(x+M)/d⌋₊
  have h₁ : 0 ≤ (x+M)/d := div_nonneg (by linarith [(abs_le.mp hx).1]) hd.le
  refine ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),?_⟩
  · have hi : (i:ℝ) ≤ ⌈2*M/d⌉₊ := (Nat.floor_le h₁).trans
      ((div_le_div_of_nonneg_right (by linarith [(abs_le.mp hx).2]) hd.le).trans (Nat.le_ceil _))
    exact_mod_cast hi
  have hi : (i:ℝ)*d ≤ x+M := (le_div_iff₀ hd).mp (Nat.floor_le h₁)
  have hj : x+M < (i+1:ℝ)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  constructor <;> linarith

theorem global_oscillation (h : Brownian.Law σ 2) (M u : ℝ) (hd : 0 < d) :
    Except (σ : Measure Line) (count M d*(4*exp 1*exp (-u)))
      (Osc M d (2*(√(21*d)*u))) := by
  have hi := all_except (S := Finset.range (count M d))
    (P := fun (i : ℕ) (f : Line) => ∀ x ∈ Icc (-M+i*d) (-M+i*d+21*d), |f x-f (-M+i*d)| ≤ √(21*d)*u)
    (fun _ _ => local_oscillation h _ u (show 0 < 21*d by positivity))
  rw [Finset.card_range] at hi
  apply hi.imp
  intro f hf x y hx hy hxy
  obtain ⟨i,hi,hl,hr⟩ := grid_cover hd (show |min x y| ≤ M by
    rcases min_choice x y with he|he <;> rwa [he])
  have h₁ : -M+(i:ℝ)*d ≤ x := hl.trans (min_le_left _ _)
  have h₂ : -M+(i:ℝ)*d ≤ y := hl.trans (min_le_right _ _)
  have h₃ : x ≤ -M+(i:ℝ)*d+21*d := by
    rcases min_choice x y with he|he <;> linarith only [he,hr,(abs_le.mp hxy).2,hd]
  have h₄ : y ≤ -M+(i:ℝ)*d+21*d := by
    rcases min_choice x y with he|he <;> linarith only [he,hr,(abs_le.mp hxy).1,hd]
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (hf i hi x ⟨h₁,h₃⟩)
    ((abs_sub_comm _ _).le.trans (hf i hi y ⟨h₂,h₄⟩)))

end
end KPZ.Jump
