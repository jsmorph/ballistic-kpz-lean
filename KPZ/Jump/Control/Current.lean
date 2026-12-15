module

public import KPZ.Jump.Control.Scale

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

def Tracks (a b δ : ℝ) (w : Duo) := ∀ x ∈ Icc a b, |w.2 x - w.1 x| ≤ δ

theorem closed_tracks (a b δ : ℝ) : IsClosed {w | Tracks a b δ w} := by
  simp only [Tracks,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le
    (((continuous_eval_const _).comp continuous_snd).sub
      ((continuous_eval_const _).comp continuous_fst)).abs continuous_const

theorem Tracks.mono {w : Duo} (h : Tracks a b δ w) (hl : a ≤ c) (hr : e ≤ b) (he : δ ≤ ε) :
    Tracks c e ε w :=
  fun x hx => (h x ⟨hl.trans hx.1,hx.2.trans hr⟩).trans he

@[simp] theorem tracks_anchor (a b δ l : ℝ) (w : Duo) :
    Tracks a b δ (anchor l w) ↔ Tracks a b δ w := by simp [Tracks,anchor]

theorem via_law {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {F : Ω → Ξ} {P : Ξ → Prop}
    (h : MeasurePreserving F μ ν) (hm : MeasurableSet {x | P x})
    (he : Except μ ε (fun w => P (F w))) : Except ν ε P := by
  change ν.real {x | P x}ᶜ ≤ ε
  rw [← h.measureReal_preimage hm.compl.nullMeasurableSet]
  exact he

theorem current_cover (h : Normalized σ ν) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ τ : Time, τ.val ≤ 1 → ∀ v : ℝ, 1 ≤ v →
      ∀ M l : ℝ, Except (source σ ν τ l)
        (count M (canonicalWidth τ)*(C*exp (-v)))
        (Tracks (-M) M (C*v^p*canonicalHeight τ)) := by
  obtain ⟨C,p,hC,hp,he⟩ := h.bounds 2 1
  refine ⟨C,p,hC,hp,fun τ ht v hv M l => ?_⟩
  let d := canonicalWidth τ
  have hd := canonicalWidth_pos τ
  have hi := all_except (S := Finset.range (count M d))
    (P := fun (i : ℕ) (w : Pair) => ∀ y : ℝ, |y-(-M+i*d)| ≤ d →
      |Profiles.evolve τ w y - w.1 y| ≤ C*v^p*canonicalHeight τ) (C := C*exp (-v))
    (μ := (σ.prod ν : Measure Pair)) (by
      intro i _
      apply (he τ ht (-M+i*d) v hv).imp
      intro w hw y hy
      simpa [addDrift] using (hw 0 zero_lip y hy).change)
  rw [Finset.card_range] at hi
  apply via_law (source_law _ _ _ _) (closed_tracks _ _ _).measurableSet
  apply hi.imp
  intro w hw
  rw [Function.comp_apply,tracks_anchor]
  intro y hy
  obtain ⟨i,hi,hl,hr⟩ := grid_cover hd (abs_le.mpr hy)
  exact hw i hi y (abs_le.mpr ⟨by unfold d;linarith,by unfold d;linarith⟩)

theorem current_control (h : Normalized σ ν) (N : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ τ : Time, AtScale (u^4) τ → ∀ M : ℝ, 0 ≤ M → M ≤ u+2 →
      ∀ l : ℝ, Except (source σ ν τ l) (1/u^N) (Tracks (-M) M (fluct u)) := by
  obtain ⟨C,p,hC,_,he⟩ := current_cover h
  filter_upwards [union_rate p hC 80 N,eventually_ge_atTop (1:ℝ)] with u hu hu' τ hτ M hM hM' l
  have hu₀ := zero_lt_one.trans_le hu'
  have ht := hτ.small (one_le_pow₀ hu')
  obtain ⟨v,hv,hw,hv'⟩ := hu
  let d := canonicalWidth τ
  have hw' : C*v^p*canonicalHeight τ ≤ fluct u := by
    refine (mul_le_mul_of_nonneg_right hw (canonicalHeight_pos τ).le).trans ?_
    rw [hτ.short_height hu₀,fluct]
    field_simp
    exact one_le_pow₀ hu'
  have hj : (count M d:ℝ) * (C*exp (-v)) ≤ 1/u^N := by
    rw [show d = 1/u^80 from hτ.short_width hu₀]
    exact hv' M hM hM'
  exact ((he τ ht v hv M l).mono hj).imp fun _ h => h.mono le_rfl le_rfl hw'

theorem source_osc (h : Normalized σ ν) (τ : Time) (l : ℝ)
    (he : Except (σ : Measure Line) ε (Osc M d δ)) :
    Except (source σ ν τ l) ε (fun w => Osc M d δ w.1) ∧
    Except (source σ ν τ l) ε (fun w => Osc M d δ w.2) := by
  have hi : MeasurePreserving Prod.fst (σ.prod ν : Measure Pair) σ := measurePreserving_fst
  constructor
  · apply via_law (source_law _ _ _ _) ((closed_osc _ _ _).measurableSet.preimage measurable_fst)
    apply (he.pull hi).imp
    intro w hw
    simpa [anchor,step] using hw
  apply via_law (source_law _ _ _ _) ((closed_osc _ _ _).measurableSet.preimage measurable_snd)
  apply (he.pull (Flat.update_law h τ)).imp
  intro w hw
  change Osc M d δ (rebase (Profiles.evolve τ w) (w.1 l))
  rw [osc_rebase]
  intro x y hx hy hxy
  simpa using hw x y hx hy hxy

end
end KPZ.Jump
