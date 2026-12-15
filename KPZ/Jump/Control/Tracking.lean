module

public import KPZ.Jump.Control.Current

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

variable {P Q₀ : FieldLaw} {g₀ : ℝ} {w₀ : Duo}
  {μ μ' : Measure Duo}

theorem Marginal.exception {A : Duo → Prop} {S T : Set ℝ}
    (h : Marginal μ μ' S T ε) (hm : MeasurableSet {w | A w})
    (hv : ∀ v w : Duo, EqOn v.1 w.1 S → EqOn v.2 w.2 T → (A v ↔ A w))
    (he : Except μ' δ A) : Except μ (δ+ε) A := by
  let B := {w | A w}ᶜ
  have hi : Test 1 (B.indicator fun _ => (1:ℝ)) :=
    ⟨measurable_const.indicator hm.compl,fun w => by simp [Set.indicator];split <;> norm_num⟩
  have hj : Visible S T (B.indicator fun _ => (1:ℝ)) := by
    intro v w h₁ h₂
    have hh : v ∈ B ↔ w ∈ B := not_congr (hv v w h₁ h₂)
    by_cases h' : v ∈ B
    · rw [indicator_of_mem h',indicator_of_mem (hh.mp h')]
    rw [indicator_of_notMem h',indicator_of_notMem (mt hh.mpr h')]
  have hw := h _ hi hj
  change μ'.real B ≤ δ at he
  change μ.real B ≤ δ+ε
  have hB : MeasurableSet B := hm.compl
  change |(∫ w, B.indicator (1 : Duo → ℝ) w ∂μ)-∫ w, B.indicator 1 w ∂μ'| ≤ ε at hw
  rw [integral_indicator_one hB,integral_indicator_one hB] at hw
  linarith only [he,(abs_le.mp hw).2]

theorem Marginal.tracks {S T : Set ℝ} (h : Marginal μ μ' S T ε)
    (hs : Icc a b ⊆ S) (ht : Icc a b ⊆ T) (he : Except μ' δ (Tracks a b η)) :
    Except μ (δ+ε) (Tracks a b η) := by
  apply h.exception (closed_tracks _ _ _).measurableSet _ he
  intro v w h₁ h₂
  apply forall_congr'
  intro x
  exact forall_congr' fun hx => by rw [h₁ (hs hx),h₂ (ht hx)]

theorem Marginal.input {S : Set ℝ} (h : Marginal μ μ' univ S ε)
    (he : Except μ' δ (fun w => Osc M d η w.1)) :
    Except μ (δ+ε) (fun w => Osc M d η w.1) := by
  apply h.exception ((closed_osc _ _ _).measurableSet.preimage measurable_fst) _ he
  intro v w h₁ _
  exact iff_of_eq (congrArg (Osc M d η) (ContinuousMap.ext (fun x => h₁ (mem_univ x))))

theorem Marginal.output {S : Set ℝ} (h : Marginal μ μ' S univ ε)
    (he : Except μ' δ (fun w => Osc M d η w.2)) :
    Except μ (δ+ε) (fun w => Osc M d η w.2) := by
  apply h.exception ((closed_osc _ _ _).measurableSet.preimage measurable_snd) _ he
  intro v w _ h₂
  exact iff_of_eq (congrArg (Osc M d η) (ContinuousMap.ext (fun x => h₂ (mem_univ x))))

structure Regular (M g δ : ℝ) (w : Duo) : Prop where
  input : Osc (M+2) g δ w.1
  output : Osc (M+2) g δ w.2
  tracks : Tracks (-M) M (3*δ) w

theorem regular (hδ : 0 ≤ δ) (hg : 0 < g₀) (hg' : g₀ ≤ 1/10)
    (hz : z ∈ positions M g₀)
    (hi : Osc (M+2) g₀ δ w₀.1) (ho : Osc (M+2) g₀ δ w₀.2)
    (hl : Tracks (-M-2) z δ w₀) (hr : Tracks (z+g₀) (M+2) δ w₀) :
    Regular M g₀ δ w₀ := by
  obtain ⟨hl',hr'⟩ := hz
  refine ⟨hi,ho,?_⟩
  rintro x ⟨hx,hy⟩
  rcases le_total x z with h|h
  · exact (hl x ⟨by linarith,h⟩).trans (by linarith)
  rcases le_total (z+g₀) x with h'|h'
  · exact (hr x ⟨h',by linarith⟩).trans (by linarith)
  have hz' : |z| ≤ M+2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hx' : |x| ≤ M+2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₁ := hi z x hz' hx' (abs_le.mpr ⟨by linarith,by linarith⟩)
  have h₂ := ho x z hx' hz' (abs_le.mpr ⟨by linarith,by linarith⟩)
  have h₃ := hl z ⟨by linarith,le_rfl⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add h₂
    ((abs_sub_le _ _ _).trans (add_le_add h₃ h₁))).trans_eq (by ring))

theorem regular_of_marginals [IsProbabilityMeasure μ]
    (hL : Marginal μ (base σ P τ M) (Icc (-M-2) z) univ (2*ε))
    (hR : Marginal μ (base σ Q₀ τ M) univ (Icc (z+g₀) (M+2)) ε)
    (h : Normalized σ P) (h' : Normalized σ Q₀)
    (hg : 0 < g₀) (hg' : g₀ ≤ 1/10) (hδ : 0 ≤ δ)
    (hi : Except (σ : Measure Line) ε (Osc (M+2) g₀ δ))
    (hl : Except (base σ P τ M) ε (Tracks (-(M+2)) (M+2) δ))
    (hr : Except (base σ Q₀ τ M) ε (Tracks (-(M+2)) (M+2) δ))
    (hz : z ∈ positions M g₀) :
    Except μ (10*ε) (Regular M g₀ δ) := by
  have h₁ := hR.input (source_osc h' τ (-M-2) hi).1
  have h₂ := hL.output (source_osc h τ (-M-2) hi).2
  have h₃ := hL.tracks Subset.rfl (subset_univ _)
    (hl.imp (Q := Tracks (-M-2) z δ) (fun _ hw =>
      hw.mono (by linarith) (by linarith [hz.2]) le_rfl))
  have h₄ := hR.tracks (subset_univ _) Subset.rfl
    (hr.imp (Q := Tracks (z + g₀) (M+2) δ)
      (fun _ hw => hw.mono (by linarith [hz.1]) le_rfl le_rfl))
  refine (((h₁.and h₂).and (h₃.and h₄)).mono (le_of_eq (by ring))).imp
    (fun w hw => Jump.regular hδ hg hg' hz hw.1.1 hw.1.2 hw.2.1 hw.2.2)

theorem Slide.regular (Γ : Slide (base σ P τ M) (base σ Q₀ τ M) M g₀ ε)
    (h : Normalized σ P) (h' : Normalized σ Q₀)
    (hM : 1 ≤ M) (hg : 0 < g₀) (hg' : g₀ ≤ 1/10) (hδ : 0 ≤ δ)
    (hi : Except (σ : Measure Line) ε (Osc (M+2) g₀ δ))
    (hl : Except (base σ P τ M) ε (Tracks (-(M+2)) (M+2) δ))
    (hr : Except (base σ Q₀ τ M) ε (Tracks (-(M+2)) (M+2) δ))
    (hj : i ≤ count M g₀) :
    Except (Γ.law i) (10*ε) (Regular M g₀ δ) := by
  exact regular_of_marginals (Γ.left i hj) (Γ.right i hj) h h' hg hg' hδ hi hl hr
    (location_mem hM hg hj)

end
end KPZ.Jump
