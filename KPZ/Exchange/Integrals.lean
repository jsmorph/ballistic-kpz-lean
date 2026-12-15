module

public import KPZ.Comparison.Endpoint.Events

@[expose] public section

namespace KPZ.Exchange

open MeasureTheory Filter Set Comparison.Endpoint
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {P Q : Measure Y}
  {A : X → Prop} {B : X × Y → Prop} {K C a b : ℝ}

private def fee (μ : Measure X) (A : X → Prop) (K : ℝ) :=
  (toMeasurable μ {x | ¬A x}).indicator (fun _ => K)

private theorem fee_bound (x : X) (hk : 0 ≤ K) : 0 ≤ fee μ A K x :=
  indicator_nonneg (fun _ _ => hk) _

private theorem fee_eq (x : X) (h : ¬A x) : fee μ A K x = K :=
  indicator_of_mem (subset_toMeasurable _ _ (show x ∈ {x | ¬ A x} from h)) _

private theorem fee_integral (h : Except μ a A) (hk : 0 ≤ K) :
    (∫ x, fee μ A K x ∂μ) ≤ a*K := by
  rw [fee,integral_indicator_const _ (measurableSet_toMeasurable _ _),smul_eq_mul,
    Measure.real_def,measure_toMeasurable]
  exact mul_le_mul_of_nonneg_right h hk

private def charge (μ : Measure X) (P : Measure Y) (A : X → Prop) (B : X × Y → Prop)
    (K C : ℝ) (w : X × Y) :=
  fee μ A K w.1 + fee (μ.prod P) B C w

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private theorem integrable_fee : Integrable (fee μ A K) μ :=
  (integrable_const _).indicator (measurableSet_toMeasurable _ _)

private theorem integrable_charge :
    Integrable (charge μ P A B K C) (μ.prod P) :=
  (integrable_fee.comp_fst _).add integrable_fee

private theorem charge_integral (ha : Except μ a A) (hb : Except (μ.prod P) b B)
    (hk : 0 ≤ K) (hc : 0 ≤ C) :
    (∫ x, ∫ y, charge μ P A B K C (x,y) ∂P ∂μ) ≤ a*K+b*C := by
  rw [← integral_prod _ integrable_charge]
  unfold charge
  rw [integral_add (integrable_fee.comp_fst _) integrable_fee,integral_fun_fst,
    probReal_univ,one_smul]
  exact add_le_add (fee_integral ha hk) (fee_integral hb hc)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
private theorem norm_gap (hk : 0 ≤ K) (hc : 0 ≤ C)
    {x : X} {f g : Y → ℂ} (hf : Integrable f P) (hg : Integrable g P)
    (hi : Integrable (fun y => charge μ P A B K C (x,y)) P)
    (h : ∀ y, ‖f y-g y‖ ≤ C ∧ (B (x,y) → ‖f y-g y‖ ≤ K ∧ (A x → f y = g y))) :
    ‖(∫ y, f y ∂P) - ∫ y, g y ∂P‖ ≤ ∫ y, charge μ P A B K C (x,y) ∂P := by
  rw [← integral_sub hf hg]
  apply norm_integral_le_of_norm_le hi
  filter_upwards with y
  unfold charge
  by_cases hb : B (x,y)
  · obtain ⟨hk',ha⟩ := (h y).2 hb
    apply le_add_of_le_of_nonneg _ (fee_bound _ hc)
    by_cases he : A x
    · rw [ha he,sub_self,norm_zero]
      exact fee_bound _ hk
    rw [fee_eq x he]
    exact hk'
  rw [fee_eq (x,y) hb]
  exact le_add_of_nonneg_of_le (fee_bound _ hk) (h y).1

theorem comparison (ha : Except μ a A) (hp : Except (μ.prod P) b B)
    (hq : Except (μ.prod Q) b B) (hk : 0 ≤ K) (hc : 0 ≤ C) {f : X × Y → ℂ}
    (hf : Integrable f (μ.prod P)) (hf' : Integrable f (μ.prod Q))
    (h : ∀ᵐ x ∂μ, ∃ g : Y → ℂ, Integrable g P ∧ Integrable g Q ∧
      (∫ y, g y ∂P) = (∫ y, g y ∂Q) ∧ ∀ y, ‖f (x,y)-g y‖ ≤ C ∧
      (B (x,y) → ‖f (x,y)-g y‖ ≤ K ∧ (A x → f (x,y) = g y))) :
    ‖(∫ w, f w ∂μ.prod P) - ∫ w, f w ∂μ.prod Q‖ ≤ 2*(a*K+b*C) := by
  have hi := integrable_charge (μ := μ) (P := P) (A := A) (B := B) (K := K) (C := C)
  have hi' := integrable_charge (μ := μ) (P := Q) (A := A) (B := B) (K := K) (C := C)
  rw [integral_prod _ hf,integral_prod _ hf',← integral_sub hf.integral_prod_left
    hf'.integral_prod_left,two_mul]
  refine (norm_integral_le_of_norm_le
    (hi.integral_prod_left.add hi'.integral_prod_left) ?_).trans ?_
  · filter_upwards [h,hi.prod_right_ae,hi'.prod_right_ae,hf.prod_right_ae,hf'.prod_right_ae]
      with x hx h₁ h₂ h₃ h₄
    obtain ⟨g,hp',hq',he,hg⟩ := hx
    have h₅ := norm_gap hk hc h₄ hq' h₂ hg
    rw [← he] at h₅
    exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ y, g y ∂P) _).trans
      (add_le_add (norm_gap hk hc h₃ hp' h₁ hg) ((norm_sub_rev _ _).trans_le h₅))
  simp only [Pi.add_apply]
  rw [integral_add hi.integral_prod_left hi'.integral_prod_left]
  exact add_le_add (charge_integral ha hp hk hc) (charge_integral ha hq hk hc)

end

end KPZ.Exchange
