module

public import KPZ.Horizon.Running

@[expose] public section

namespace KPZ.Horizon

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Profiles KPZDirectedLandscape Intrinsic Drift Set

variable {f g d : Line} {a b r x y : ℝ}

def gap (a b : ℝ) (f g : Line) := g + linearDrift b - (f + linearDrift a)

def upper (a b : ℝ) (f g : Line) : Line :=
  f + linearDrift a + ⟨running (gap a b f g),continuous_running _⟩

@[fun_prop] theorem measurable_upper {Ω : Type*} [MeasurableSpace Ω]
    {F G : Ω → Line} (a b : ℝ) (hf : Measurable F) (hg : Measurable G) :
    Measurable (fun w => upper a b (F w) (G w)) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun x => ?_
  exact ((ContinuousMap.measurable_eval x).comp (hf.add_const _)).add
    ((measurable_running x).comp ((hg.add_const _).sub (hf.add_const _)))

theorem cone_mono {m δ : ℝ} (hδ : 0 ≤ δ) (hm : δ ≤ m) (hxy : x ≤ y) :
    m*x + δ*|x| ≤ m*y + δ*|y| := by
  have he := abs_sub_abs_le_abs_sub x y
  rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at he
  nlinarith only [mul_le_mul_of_nonneg_left he hδ,
    mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hxy)]

theorem gap_finite (hab : a < b) (hf : Sublinear f) (hg : Sublinear g) (x : ℝ) :
    finite (gap a b f g) x := by
  let δ := (b-a)/2
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨C,_,hc⟩ := hf δ hδ
  obtain ⟨D,_,hd⟩ := hg δ hδ
  refine ⟨C+D+((b-a)*x + (2*δ)*|x|),fun z hz => ?_⟩
  have hu := cone_mono (by positivity : 0 ≤ 2*δ) (by unfold δ; linarith : 2*δ ≤ b-a) hz
  change g z + b*z - (f z + a*z) ≤ _
  linarith only [hu,(abs_le.mp (hc z)).1,(abs_le.mp (hd z)).2]

theorem upper_eq (hab : a < b) (hf : Sublinear f) (hg : Sublinear g) (x : ℝ) :
    upper a b f g x = (f x + a*x) + ⨆ z : Iic x, (g z + b*z) - (f z + a*z) :=
  congrArg ((f x+a*x) + ·) (running_eq (gap_finite hab hf hg x))

theorem upper_lower (hab : a < b) (hf : Sublinear f) (hg : Sublinear g) (x : ℝ) :
    g x + b*x ≤ upper a b f g x := by
  have hl := le_running (gap_finite hab hf hg x) le_rfl
  change _ ≤ f x + a*x + running (gap a b f g) x
  exact sub_le_iff_le_add'.mp hl

theorem upper_mono (hab : a < b) (hf : Sublinear f) (hg : Sublinear g) :
    Monotone fun x => upper a b f g x - (f x + a*x) := by
  intro x y hxy
  simp only [upper,ContinuousMap.add_apply,linearDrift_apply,ContinuousMap.coe_mk,
    add_sub_cancel_left]
  exact (running_le_iff (gap_finite hab hf hg x)).mpr fun _ hz =>
    le_running (gap_finite hab hf hg y) (hz.trans hxy)

theorem difference (hab : a < b) (hf : Sublinear f) (hg : Sublinear g) (hxy : x ≤ y)
    (hne : upper a b f g x - (f x+a*x) ≠ upper a b f g y - (f y+a*y)) :
    ∃ z ∈ Icc x y, upper a b f g z = g z + b*z := by
  let d := gap a b f g
  obtain ⟨z,hz,he⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hxy) d.continuous.continuousOn
  have hl := lt_of_le_of_ne (upper_mono hab hf hg hxy) hne
  simp only [upper,ContinuousMap.add_apply,linearDrift_apply,ContinuousMap.coe_mk,
    add_sub_cancel_left] at hl
  have hm : running d y ≤ max (running d x) (d z) := by
    refine (running_le_iff (gap_finite hab hf hg y)).mpr fun u hu => ?_
    rcases le_total u x with h|h
    · exact le_max_of_le_left (le_running (gap_finite hab hf hg x) h)
    exact le_max_of_le_right (he ⟨h,hu⟩)
  have hu : running d y ≤ d z := (le_max_iff.mp hm).resolve_left (not_le.mpr hl)
  have hz' : running d z ≤ d z := by
    exact (running_le_iff (gap_finite hab hf hg z)).mpr fun _ h =>
      (le_running (gap_finite hab hf hg y) (h.trans hz.2)).trans hu
  refine ⟨z,hz,le_antisymm ?_ (upper_lower hab hf hg _)⟩
  exact add_le_of_le_sub_left hz'

theorem upper_sublinear (hab : a < b) (hf : Sublinear f) (hg : Sublinear g) :
    Sublinear (upper a b f g - linearDrift b) := by
  intro ε hε
  let δ := min (ε/3) ((b-a)/2)
  have hδ : 0 < δ := lt_min (by positivity) (by linarith)
  have hδ₁ : 3*δ ≤ ε := by linarith only [show δ ≤ ε/3 from min_le_left _ _]
  have hδ₂ : 2*δ ≤ b-a := by linarith only [show δ ≤ (b-a)/2 from min_le_right _ _]
  obtain ⟨C,hC,hc⟩ := hf δ hδ
  obtain ⟨D,hD,hd⟩ := hg δ hδ
  refine ⟨2*C+D,by positivity,fun x => ?_⟩
  have hu : running (gap a b f g) x ≤ C+D+((b-a)*x + (2*δ)*|x|) := by
    refine (running_le_iff (gap_finite hab hf hg x)).mpr fun z hz => ?_
    change g z + b*z - (f z + a*z) ≤ _
    linarith only [cone_mono (by positivity) hδ₂ hz,(abs_le.mp (hc z)).1,(abs_le.mp (hd z)).2]
  have h₁ := mul_le_mul_of_nonneg_right hδ₁ (abs_nonneg x)
  change |upper a b f g x - b*x| ≤ _
  rw [abs_le]
  constructor
  · linarith only [(abs_le.mp (hd x)).1,hC,h₁,upper_lower hab hf hg x,
      mul_nonneg hδ.le (abs_nonneg x)]
  change f x + a*x + running (gap a b f g) x - b*x ≤ _
  linarith only [hu,(abs_le.mp (hc x)).2,h₁]

end
end KPZ.Horizon
