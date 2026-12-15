module

public import KPZ.Jump.Move.Reverse
public import KPZ.Jump.Move.Marginal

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

variable {μ μ' : Measure Duo} {D₀ : Duo → Duo} {π₀ U₀ : Duo → Line}
  {G₀ : Duo × Passage → Line} {φ : Duo × Line × Line → ℝ}

theorem transfer (h : Renew μ ν D₀ U₀ G₀ δ) (g : Fill μ' D₀ π₀)
    (hj : ∀ Ψ : Duo × Line → ℝ, Test 1 Ψ →
      |(∫ w, ∫ u : unitInterval, Ψ (D₀ w,g.fn (D₀ w,u)) ∂volume ∂μ) -
        ∫ w, Ψ (D₀ w,π₀ w) ∂μ'| ≤ ε) (hφ : Test 1 φ) :
    |(∫ w, ∫ u : unitInterval, φ (D₀ w,U₀ w,g.fn (D₀ w,u)) ∂volume ∂μ) -
      ∫ w, ∫ F, φ (D₀ w,G₀ (D₀ w,F),π₀ w) ∂(ν : Measure Passage) ∂μ'| ≤ δ+ε := by
  have hg : Test 1 (fun p : (Duo × Line) × unitInterval =>
      φ (p.1.1,p.1.2,g.fn (p.1.1,p.2))) :=
    hφ.comp (show Measurable (fun p : (Duo × Line) × unitInterval =>
      (p.1.1,p.1.2,g.fn (p.1.1,p.2))) by fun_prop)
  have hm := h.measurable
  have hi : Test 1 (fun p : (Duo × Line) × Passage =>
      φ (p.1.1,G₀ (p.1.1,p.2),p.1.2)) :=
    hφ.comp (show Measurable (fun p : (Duo × Line) × Passage =>
      (p.1.1,G₀ (p.1.1,p.2),p.1.2)) by fun_prop)
  have he := h.compare _ (hg.integrate_right volume)
  have hf := hj _ (hi.integrate_right (ν : Measure Passage))
  have swap (w : Duo) :
      (∫ F, ∫ u : unitInterval, φ (D₀ w,G₀ (D₀ w,F),g.fn (D₀ w,u)) ∂volume ∂(ν : Measure Passage)) =
      ∫ u : unitInterval, ∫ F, φ (D₀ w,G₀ (D₀ w,F),g.fn (D₀ w,u)) ∂(ν : Measure Passage) ∂volume := by
    apply integral_integral_swap
    exact (hg.comp (show Measurable (fun p : Passage × unitInterval =>
      ((D₀ w,G₀ (D₀ w,p.1)),p.2)) by fun_prop)).integrable _
  rw [integral_congr_ae (μ := μ) (ae_of_all _ swap)] at he
  exact (abs_sub_le _ _ _).trans (add_le_add he hf)

def outputView (a b c e : ℝ) (w : Duo) : Views :=
  (w.1,portion a b w.2,portion c e w.2)

def inputView (a b c e : ℝ) (w : Duo) : Views :=
  (w.2,portion a b w.1,portion c e w.1)

@[fun_prop] theorem measurable_outputView (a b c e : ℝ) :
    Measurable (outputView a b c e) := by unfold outputView;fun_prop

@[fun_prop] theorem measurable_inputView (a b c e : ℝ) :
    Measurable (inputView a b c e) := by unfold inputView;fun_prop

theorem portion_portion (hl : l ≤ a) (hab : a ≤ b) (hr : b ≤ r) (f : Line) :
    portion a b (portion l r f) = portion a b f :=
  portion_eq hab fun _ hx => portion_inside ⟨hl.trans hx.1,hx.2.trans hr⟩ _

theorem fresh_portion (hl : l ≤ a-d) (hr : b+d ≤ r) (hab : a-d ≤ b+d)
    (τ : Time) (f : Line) (F : Passage) :
    fresh τ d a b (portion l r f) F = fresh τ d a b f F := by
  ext y
  simp only [fresh]
  have he := local_shift (f := portion l r f) (g := f) (c := 0) hab τ y
    (fun x hx => by rw [portion_inside (show x ∈ Icc l r from ⟨hl.trans hx.1,hx.2.trans hr⟩),
      add_zero]) F
  simpa using he

namespace Interpolation

variable [IsProbabilityMeasure μ] {φ : Views → ℝ}

theorem retain_input (Γ : Interpolation μ μ' (cut l z x r) ε)
    (h : Renew μ ν (cut l z x r) (fun w => portion a b w.2) (newLeft τ d a b) δ)
    (hl : l ≤ a-d) (hz : b+d ≤ z) (hab : a-d ≤ b+d)
    (hx : x ≤ c) (hce : c ≤ e) (hr : e ≤ r) (hφ : Test 1 φ) :
    |(∫ w, φ (outputView a b c e w) ∂Γ.law) -
      ∫ w, ∫ F, φ (w.1,newLeft τ d a b (w,F),portion c e w.2)
        ∂(ν : Measure Passage) ∂μ'| ≤ δ+ε := by
  have hg : Test 1 (fun p : Duo × Line × Line => φ (p.2.2,p.2.1,portion c e p.1.2)) :=
    hφ.comp (show Measurable (fun p : Duo × Line × Line =>
      (p.2.2,p.2.1,portion c e p.1.2)) by fun_prop)
  have he := transfer h Γ.left (fun _ hh => Γ.left_joint hh) hg
  simp only [cut,newLeft,portion_portion hx hce hr,fresh_portion hl hz hab] at he
  have hi : Test 1 (fun w => φ (outputView a b c e w)) := hφ.comp (measurable_outputView _ _ _ _)
  rw [Γ.forward hi]
  exact he

theorem retain_output (Γ : Interpolation μ μ' (cut l z x r) ε)
    (h : Renew μ' ν (cut l z x r) (fun w => portion c e w.1) (newRight τ d c e) δ)
    (hl : l ≤ a) (hab : a ≤ b) (hz : b ≤ z)
    (hx : x ≤ c-d) (hr : e+d ≤ r) (hce : c-d ≤ e+d) (hφ : Test 1 φ) :
    |(∫ w, φ (inputView a b c e w) ∂Γ.law) -
      ∫ w, ∫ F, φ (w.2,portion a b w.1,newRight τ d c e (w,F))
        ∂(ν : Measure Passage) ∂μ| ≤ ε+(δ+ε) := by
  have hg : Test 1 (fun p : Duo × Line × Line => φ (p.2.2,portion a b p.1.1,p.2.1)) :=
    hφ.comp (show Measurable (fun p : Duo × Line × Line =>
      (p.2.2,portion a b p.1.1,p.2.1)) by fun_prop)
  have he := transfer h Γ.right (fun _ hh => Γ.right_joint hh) hg
  simp only [cut,newRight,portion_portion hl hab hz,← portion_neg,fresh_portion hx hr hce] at he
  have hi : Test 1 (fun w => φ (inputView a b c e w)) := hφ.comp (measurable_inputView _ _ _ _)
  exact (abs_sub_le _ _ _).trans (add_le_add (Γ.backward hi) he)

end Interpolation

end
end KPZ.Jump
