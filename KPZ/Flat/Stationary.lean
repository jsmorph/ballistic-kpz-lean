module

public import KPZ.Flat.Transfer
public import KPZ.Flat.Tests

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

variable {σ : LineLaw} {P Q : FieldLaw} {τ : Time} {f g : Line} {F : Passage} {d : ℝ}

def Growth (σ : LineLaw) := ∀ᵐ f ∂(σ : Measure Line), Sublinear f

theorem update_law (h : Normalized σ P) (τ : Time) :
    MeasurePreserving (update τ) (σ.prod P : Measure Pair) σ := by
  have he : TiltLaw.advance τ 0 = update τ := by
    funext w
    simp [TiltLaw.advance,TiltLaw.output,addDrift]
  exact he ▸ h.stationary τ 0

theorem pinned (h : Normalized σ P) : Pinned σ := by
  let τ : Time := ⟨1,zero_lt_one⟩
  unfold Pinned
  have hm := update_law h τ
  rw [← hm.map_eq,ae_map_iff hm.measurable.aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)]
  exact ae_of_all _ fun w => by simp

theorem shift_growth (hf : Sublinear f) (he : ∀ x, g x = f x + d) :
    Sublinear g := by
  intro ε hε
  obtain ⟨C,hC,hc⟩ := hf ε hε
  refine ⟨C+|d|,by positivity,fun x => ?_⟩
  rw [he]
  exact (abs_add_le _ _).trans (by linarith [hc x])

theorem neg_growth (hf : Sublinear f) : Sublinear (-f) := by
  intro ε hε
  simpa using hf ε hε

theorem evolved_growth (h : Normalized σ P) (hs : Growth σ) (τ : Time) :
    ∀ᵐ w ∂(σ.prod P : Measure Pair), Sublinear (Profiles.evolve τ w) := by
  filter_upwards [(update_law h τ).quasiMeasurePreserving.ae hs] with w hw
  exact shift_growth hw (d := Profiles.evolve τ w 0) fun _ => by simp

def Good (F : Passage) := ∀ τ : Time, ∀ f : Line, Sublinear f → localized τ (f,F)

theorem good_ae (h : Normalized σ P) : ∀ᵐ F ∂(P : Measure Passage), Good F := by
  obtain ⟨η,hη,he⟩ := h.coercivity
  filter_upwards [h.field.reversal.quasiMeasurePreserving.ae he] with F hF
  exact fun τ f hf => Profiles.localize τ hF hη hf

theorem Good.shift (h : Good F) (τ : Time) (hf : Sublinear f) (he : ∀ x, g x = f x + d)
    (x : ℝ) : Profiles.evolve τ (g,F) x = Profiles.evolve τ (f,F) x + d := by
  obtain ⟨⟨y,hy⟩,hm⟩ := (h τ f hf).maximizes x
  obtain ⟨⟨z,hz⟩,hn⟩ := (h τ g (shift_growth hf he)).maximizes x
  have hl := hm (mem_range_self z)
  have hr := hn (mem_range_self y)
  simp only [offer,he] at hy hz hl hr
  linarith

end
end KPZ.Flat
