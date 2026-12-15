module

public import KPZ.Comparison.Endpoint.Local

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {b : Bool} {M T t u : ℝ≥0} {x y z : ℤ} {ω η ξ : Slice}
  {A C D H P α c E F G a p q δ r : ℝ}

def BoundedBox (b : Bool) (t : ℝ≥0) (D E : ℝ) (ω : Slice) :=
  ∀ x y : ℤ, |(x : ℝ)| ≤ D*spatialWidth t → |(y : ℝ)| ≤ D*spatialWidth t →
    reaches b ω x y ∧ |cost b t ω x y| ≤ E

theorem Hypotheses.compact (h : Hypotheses) (hD : 1 ≤ D) (hq : 0 ≤ q) :
    ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ r : ℝ, 1 ≤ r → r ≤ (t : ℝ)^δ → ∀ b : Bool,
        Except (clocks t) (C*exp (-r)) (BoundedBox b t (D*r^q) (C*r^p*beta t)) := by
  obtain ⟨c,_,hu⟩ := h.uniform
  obtain ⟨C,p,δ,hC,hp,hδ,hu⟩ := hu (1/2) (by norm_num) le_rfl
  obtain ⟨K,P,d,hK,_,hd,hs⟩ := poly_shape h.window h.angle hD hq
  have hk : C ≤ C+2*K := by linarith
  refine ⟨C+2*K,max p P,min δ d,by positivity,hp.trans_le (le_max_left _ _),by positivity,?_⟩
  filter_upwards [hs,hu,eventually_ge_atTop 1] with t hs hu ht r hr hr' b
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hb := beta_pos t
  have h₀ := zero_lt_one.trans_le hr
  obtain ⟨hw,he⟩ := hs _ hr (hr'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_right _ _)))
  have hg := hu _ hr (hr'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_left _ _))) b
  apply (hg.mono (mul_le_mul_of_nonneg_right hk (exp_pos _).le)).imp
  intro ω ho x y hx hy
  have hx' : |(y:ℝ)-x| ≤ t/2 := by linarith [abs_sub (y:ℝ) x]
  have hz : |((0:ℤ):ℝ)| ≤ D*r^q*spatialWidth t := by rw [Int.cast_zero,abs_zero]; exact (abs_nonneg _).trans hx
  obtain ⟨hl,hf⟩ := ho.precise x y (by linarith) (by linarith) hx'
  refine ⟨hl,?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hr (le_max_left p P))
    (mul_pos hC hb).le
  have h₂ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hr (le_max_right p P))
    (mul_pos hK hb).le
  have h₃ := shape_nn (x := x) (y := y) (zero_lt_one.trans_le ht) (by linarith)
  unfold slabError at hf
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,he 0 x hz hx,he x y hx hy,abs_le.mp hf]

theorem Hypotheses.absolute (h : Hypotheses) (hD : 1 ≤ D) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ t : ℝ≥0, ∀ r : ℝ, 1 ≤ r → ∀ b : Bool, ∀ x : ℤ,
      Except (clocks t) (C*exp (-r)) (fun ω => ∀ y : ℤ,
        |(y : ℝ)-x| ≤ D*spatialWidth t → |cost b t ω x y| ≤ C*r^p*beta t) := by
  obtain ⟨C,p,δ,hC,hp,hδ,hu⟩ := h.compact hD (le_refl (0:ℝ))
  obtain ⟨S,hu⟩ := eventually_atTop.mp hu
  let K := (3*exp 1+speed)*((S:ℝ)+1)+1
  let H := max C K
  let P := max p (max 1 (1/δ))
  have hH : C ≤ H := le_max_left _ _
  have hP : p ≤ P := le_max_left _ _
  refine ⟨H,P,hC.trans_le hH,hp.trans_le hP,?_⟩
  intro t r hr b x
  have hr₀ := zero_lt_one.trans_le hr
  have h₀ : 0 < H := hC.trans_le hH
  by_cases ht : S ≤ t ∧ r ≤ (t : ℝ)^δ
  · apply (((hu t ht.1 r hr ht.2 b).pull (fromSiteAt_law x t)).mono
      (mul_le_mul_of_nonneg_right hH (exp_pos _).le)).imp
    intro ω hw y hy
    rw [rpow_zero,mul_one] at hw
    have hh := (hw 0 (y-x) (by simpa using (abs_nonneg _).trans hy) (by simpa)).2
    rw [cost_shift,zero_add,sub_add_cancel] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (power_mono hr hC.le hH hP) (beta_pos _).le)
  · have h₁ : 3*exp 1*((S:ℝ)+1)+1 ≤ H := by
      apply le_trans _ (le_max_right _ _)
      unfold K
      linarith only [mul_pos speed_pos (by positivity : 0 < (S:ℝ)+1)]
    have hd : 3*exp 1 ≤ H := by linarith [mul_nonneg (by positivity : 0 ≤ 3*exp 1) S.coe_nonneg]
    apply ((raw b x r t).mono (mul_le_mul_of_nonneg_right hd (exp_pos _).le)).imp
    intro ω hw y _
    have he : 3*exp 1*t+r ≤ H*r^P := (raw_error hδ hr ht).trans
      (power_mono hr (by positivity) h₁ (le_max_right _ _))
    have h₂ : speed*t ≤ H*r^P := by
      have h₂ := large_parameter hδ (show 1/δ ≤ P from
        (le_max_right _ _).trans (le_max_right _ _)) hr ht
      apply (mul_le_mul_of_nonneg_left h₂ speed_pos.le).trans
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans _ (le_max_right _ _)
      unfold K
      linarith only [mul_pos (by positivity : 0 < 3*exp 1) (by positivity : 0 < (S:ℝ)+1)]
    have h₃ := le_mul_of_one_le_right (by positivity : 0 ≤ H*r^P) (beta_one_le t)
    rw [abs_le]
    exact ⟨(neg_le_neg (he.trans h₃)).trans (hw.bound (by positivity) t y),
      (cost_upper _ _ _ _ _).trans (h₂.trans h₃)⟩

end
end KPZ.Comparison.Endpoint
