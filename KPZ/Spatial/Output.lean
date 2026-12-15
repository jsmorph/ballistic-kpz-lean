module

public import KPZ.Spatial.Cover

@[expose] public section

namespace KPZ.Spatial

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open Drift Intrinsic
variable {σ : LineLaw} {ν : FieldLaw} {τ : Time} {ι : Type} [Fintype ι]
variable {A T : ℝ≥0} {C p M R u a b y : ℝ} {f : Line} {F G : Passage}

private theorem compare (h : Bound canonicalHeight canonicalWidth C p τ u (f,F) y)
    (h' : localized τ (f,G))
    (he : ∀ x : ℝ, |x-y| ≤ C*u^p*canonicalWidth τ →
      fieldAt F 0 τ.val τ.property x y = fieldAt G 0 τ.val τ.property x y) :
    Profiles.evolve τ (f,F) y ≤ Profiles.evolve τ (f,G) y := by
  obtain ⟨x,hx⟩ := (h.stable.maximizes y).1
  rw [← hx]
  have h₁ : offer τ (f,F) y x = offer τ (f,G) y x := congrArg (f x + ·) (he x (h.optimizer hx))
  exact h₁.le.trans ((h'.maximizes y).2 (mem_range_self x))

theorem local_output (h₁ : Bound canonicalHeight canonicalWidth C p τ u (f,F) y)
    (h₂ : Bound canonicalHeight canonicalWidth C p τ u (f,G) y) (hy : y ∈ Icc a b)
    (hR : C*u^p ≤ R)
    (he : ∀ x : ℝ, |x-y| ≤ C*u^p*canonicalWidth τ →
      fieldAt F 0 τ.val τ.property x y = fieldAt G 0 τ.val τ.property x y) :
    Profiles.evolve τ (f,F) y = sSup (offer τ (f,G) y '' enlarged τ R a b) := by
  have hg := h₂.stable.maximizes y
  obtain ⟨x,hx⟩ := hg.1
  have hx' := abs_le.mp ((h₂.optimizer hx).trans
    (mul_le_mul_of_nonneg_right hR (canonicalWidth_pos τ).le))
  have h₃ : IsGreatest (offer τ (f,G) y '' enlarged τ R a b) (Profiles.evolve τ (f,G) y) :=
    ⟨⟨x,⟨by linarith only [hx'.1,hy.1],by linarith only [hx'.2,hy.2]⟩,hx⟩,
      fun _ hp => hg.2 (image_subset_range _ _ hp)⟩
  rw [h₃.csSup_eq]
  exact le_antisymm (compare h₁ h₂.stable he)
    (compare h₂ h₁.stable fun _ hx => (he _ hx).symm)

def Controlled (τ : Time) (A : ℝ≥0) (C p u a b : ℝ) (w : Pair) : Prop :=
  ∀ y ∈ Icc a b, ∀ g : Line, LipschitzWith A g →
    Bound canonicalHeight canonicalWidth C p τ u (addDrift g w) y

theorem controlled (hC : 1 ≤ C) (hM : 1 ≤ M) (hab : a ≤ b)
    (hb : b ≤ a + M*canonicalWidth τ)
    (h : ∀ z, Except (σ.prod ν : Measure Pair) (C*exp (-u)) (fun w =>
      ∀ g : Line, LipschitzWith A g → ∀ y : ℝ, |y-z| ≤ canonicalWidth τ →
        Bound canonicalHeight canonicalWidth C p τ u (addDrift g w) y)) :
    Except (σ.prod ν : Measure Pair) (C*exp (-u)*(M+1)) (Controlled τ A C p u a b) := by
  have hc := zero_lt_one.trans_le hC
  have h₁ := cover (canonicalWidth_pos τ) le_rfl hM hab hb
    (show 0 ≤ C*exp (-u) by positivity) (fun z _ => h z)
  rw [one_mul] at h₁
  apply h₁.imp
  intro w hw y hy g hg
  obtain ⟨z,_,hz,hz'⟩ := hw y hy
  rw [div_one] at hz
  exact hz' g hg y hz

theorem KernelBound.output (hk : KernelBound ν) (hb : CurrentBound σ ν) : OutputBound σ ν := by
  intro A T
  obtain ⟨C,p,hC,hp,h⟩ := hb A T
  obtain ⟨D,q,hD,hq,hk⟩ := hk C p hC hp
  refine ⟨D+2*C,max p q,by linarith,hp.trans (le_max_left _ _),?_⟩
  intro τ ht u M R hu hM hR ι _ a b hab hw hs
  have hu' := zero_lt_one.trans_le hu
  have h₁ : C*u^p ≤ R := by
    apply le_trans _ hR
    exact mul_le_mul (by linarith) (rpow_le_rpow_of_exponent_le hu (le_max_left p q))
      (by positivity) (by linarith)
  have h₂ : D*u^q ≤ R := by
    apply le_trans _ hR
    exact mul_le_mul (by linarith) (rpow_le_rpow_of_exponent_le hu (le_max_right p q))
      (by positivity) (by linarith)
  obtain ⟨P,hf,hi,hP⟩ := hk τ u M R hu hM h₂ ι a b hab hw hs
  refine ⟨P,hf,hi,?_⟩
  have h₃ (i : ι) := controlled hC hM (hab i) (hw i) (fun z => h τ ht z u hu)
  have h₄ : MeasurePreserving (fun w : Line × Family ι => (w.1,w.2.1))
      (σ.prod P : Measure (Line × Family ι)) (σ.prod ν) :=
    (MeasurePreserving.id _).prod hf
  have h₅ (i : ι) : MeasurePreserving (fun w : Line × Family ι => (w.1,w.2.2 i))
      (σ.prod P : Measure (Line × Family ι)) (σ.prod ν) :=
    (MeasurePreserving.id _).prod ((measurePreserving_eval (fun _ : ι => (ν : Measure Passage)) i).comp hi)
  have h₆ : MeasurePreserving Prod.snd (σ.prod P : Measure (Line × Family ι)) P :=
    measurePreserving_snd
  have he := ((hP.pull h₆).and (simultaneous fun i => ((h₃ i).pull h₄).and
    ((h₃ i).pull (h₅ i)))).mono (d := (D+2*C)*Fintype.card ι*(M+1)*exp (-u)) (le_of_eq (by ring))
  apply he.imp
  intro w he g hg i y hy
  exact local_output ((he.2 i).1 y hy g hg) ((he.2 i).2 y hy g hg) hy h₁ (he.1 i y hy)

end
end KPZ.Spatial
