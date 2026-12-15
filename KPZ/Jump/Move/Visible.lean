module

public import KPZ.Jump.Move.Transfer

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

def Visible (S T : Set ℝ) (φ : Duo → ℝ) :=
  ∀ v w : Duo, EqOn v.1 w.1 S → EqOn v.2 w.2 T → φ v = φ w

def Marginal (μ ν : Measure Duo) (S T : Set ℝ) (ε : ℝ) :=
  ∀ φ : Duo → ℝ, Test 1 φ → Visible S T φ → |(∫ w, φ w ∂μ) - ∫ w, φ w ∂ν| ≤ ε

variable {S T₀ : Set ℝ} {μ μ' : Measure Duo} {φ : Duo → ℝ}

theorem Visible.mono (h : Visible S T₀ φ) {S' T' : Set ℝ} (hs : S ⊆ S') (ht : T₀ ⊆ T') :
    Visible S' T' φ :=
  fun v w hv hw => h v w (hv.mono hs) (hw.mono ht)

theorem Marginal.mono (h : Marginal μ μ' S T₀ ε) {S' T' : Set ℝ}
    (hs : S' ⊆ S) (ht : T' ⊆ T₀) (he : ε ≤ δ) : Marginal μ μ' S' T' δ :=
  fun _ hφ hv => (h _ hφ (hv.mono hs ht)).trans he

theorem Interpolation.left_side [IsProbabilityMeasure μ]
    (Γ : Interpolation μ μ' (cut l z b c) ε) :
    Marginal Γ.law μ (Icc l z) univ (2*ε) := by
  intro φ hφ hv
  exact Γ.final hφ fun w => hv _ _ (fun _ hx => (portion_inside hx w.1).symm) (fun _ _ => rfl)

theorem Interpolation.right_side [IsProbabilityMeasure μ]
    (Γ : Interpolation μ μ' (cut l z b c) ε) :
    Marginal Γ.law μ' univ (Icc b c) ε := by
  intro φ hφ hv
  exact Γ.initial hφ fun w => hv _ _ (fun _ _ => rfl) (fun _ hx => (portion_inside hx w.2).symm)

def joinLine (b c : ℝ) (w : Duo) : Line :=
  let η (x : ℝ) := min 1 (max 0 ((x-b)/(c-b)))
  ⟨fun x => (1-η x)*w.1 x + η x*w.2 x,by unfold η;fun_prop⟩

@[fun_prop] theorem measurable_joinLine (b c : ℝ) : Measurable (joinLine b c) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  simp only [joinLine,ContinuousMap.coe_mk]
  fun_prop

theorem join_eq (hbc : b < c) (f : Line) :
    EqOn f (joinLine b c (portion a b f,portion c e f)) (Icc a b ∪ Icc c e) := by
  rintro x (hx|hx)
  · simp [joinLine,portion_inside hx,max_eq_left
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) (sub_nonneg.mpr hbc.le))]
  have hi : 1 ≤ (x-b)/(c-b) := (one_le_div (sub_pos.mpr hbc)).mpr (sub_le_sub_right hx.1 _)
  simp [joinLine,portion_inside hx,min_eq_left (hi.trans (le_max_right _ _))]

theorem output_marginal (hbc : b < c)
    (h : ∀ ψ : Views → ℝ, Test 1 ψ →
      |(∫ w, ψ (outputView a b c e w) ∂μ) - ∫ w, ψ (outputView a b c e w) ∂μ'| ≤ ε) :
    Marginal μ μ' univ (Icc a b ∪ Icc c e) ε := by
  intro φ hφ hv
  let ψ (p : Views) := φ (p.1,joinLine b c p.2)
  have hψ : Test 1 ψ := hφ.comp (measurable_fst.prodMk ((measurable_joinLine b c).comp measurable_snd))
  have he (w : Duo) : φ w = ψ (outputView a b c e w) :=
    hv _ _ (fun _ _ => rfl) (join_eq hbc _)
  rw [integral_congr_ae (ae_of_all _ he),integral_congr_ae (μ := μ') (ae_of_all _ he)]
  exact h ψ hψ

theorem input_marginal (hbc : b < c)
    (h : ∀ ψ : Views → ℝ, Test 1 ψ →
      |(∫ w, ψ (inputView a b c e w) ∂μ) - ∫ w, ψ (inputView a b c e w) ∂μ'| ≤ ε) :
    Marginal μ μ' (Icc a b ∪ Icc c e) univ ε := by
  intro φ hφ hv
  let ψ (p : Views) := φ (joinLine b c p.2,p.1)
  have hψ : Test 1 ψ := hφ.comp (((measurable_joinLine b c).comp measurable_snd).prodMk measurable_fst)
  have he (w : Duo) : φ w = ψ (inputView a b c e w) :=
    hv _ _ (join_eq hbc _) (fun _ _ => rfl)
  rw [integral_congr_ae (ae_of_all _ he),integral_congr_ae (μ := μ') (ae_of_all _ he)]
  exact h ψ hψ

end
end KPZ.Jump
