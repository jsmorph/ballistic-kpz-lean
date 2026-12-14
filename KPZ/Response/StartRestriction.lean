module

public import KPZ.Response.PairBounds
public import KPZ.Response.Fallback
public import KPZ.Response.Preservation

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Equilibrium
open scoped ENNReal

def restrictedSecond (t : ℝ≥0) (R : ℕ) : SamplePair → ℝ :=
  initialOutput (anchor (output walk t)) t R 0

theorem initialOutput_vertical {Ω : Type*} (F : ℤ → Ω → ℝ) (p : Ω × Slice)
    (t : ℝ≥0) (R : ℕ) (i : ℤ) :
    F i p.1 - speed*t ≤ initialOutput F t R i p := by
  have h : F i p.1 ≤ candidate F i i p := by
    unfold candidate
    split
    · exact le_rfl
    · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact (sub_le_sub h (le_refl (speed*t))).trans (le_pricedMax (candidate F i)
    (show i ∈ window i R by simp) (fun _ => -(speed*t)) p)

theorem localGain_le_initial (t : ℝ≥0) (R : ℕ) (a : ℝ) (x : Heights)
    {ω : Slice} (hω : Regular ω) :
    localGain t R a 0 (x,ω) ≤ max a (initialOutput walk t R 0 (x,ω)) := by
  rw [localGain_zero]
  apply restricted_le_of_paths
  intro w hp hi
  exact initialOutput_ge walk x hω t hp hi.endpoint_mem

/-- A path confined to the window also satisfies the restriction at the time cut. -/
theorem localGain_le_split (t : ℝ≥0) (R : ℕ) (a : ℝ) (x : Heights)
    {ω η : Slice} (hω : Regular ω) (hη : Regular η) :
    localGain (t+t) R a 0 (x,join (ω,η)) ≤
      max a (gain walk t 0 (x,ω) + restrictedSecond t R ((x,ω),η)) := by
  rw [localGain_zero]
  apply restricted_le_of_paths
  intro w hp hi
  simp only [join,List.reverse_append] at hp
  obtain ⟨u,v,rfl,hu,hv⟩ := hp.split
  have h₁ := path_le_evolution (fun j => walk j x) hω hv
  have h₂ := initialOutput_ge (anchor (output walk t)) (x,ω) hη t hu hi.cut
  rw [endpoint_append,score_append,Nat.cast_add,NNReal.coe_add]
  unfold restrictedSecond
  simp only [gain,anchor,output,walk_zero,sub_zero] at h₂ ⊢
  linarith

theorem walk_gain_zero (t : ℝ≥0) : gain walk t 0 = output walk t 0 := by
  funext p
  simp [gain]

theorem restrictedSecond_integrable {V t : ℝ≥0}
    (hg : ∀ i, Integrable (gain walk t i) (sampleLaw V t)) (R : ℕ) :
    Integrable (restrictedSecond t R) (doubleLaw V t) := by
  have h (i) := output_integrable (walk_integrable V) (hg i)
  exact initialOutput_integrable (F := anchor (output walk t)) (fun i => (h i).sub (h 0)) _ _ _

theorem restrictedSecond_bounds (V t : ℝ≥0) (R : ℕ) (a : ℝ) :
    ∀ᵐ p ∂doubleLaw V t, -(2*speed*t) ≤ gain walk t 0 p.1 + restrictedSecond t R p ∧
      gain walk t 0 p.1 + restrictedSecond t R p ≤ gain walk (t+t) 0 (combine p) ∧
      localGain (t+t) R a 0 (combine p) ≤ max a (gain walk t 0 p.1 + restrictedSecond t R p) := by
  have h : MeasurePreserving (fun p : SamplePair => (p.1.2,p.2)) (doubleLaw V t)
      ((clocks t).prod (clocks t)) :=
    measurePreserving_snd.comp (measurePreserving_prodAssoc _ _ _)
  filter_upwards [h.quasiMeasurePreserving.ae (regular_pair t t)] with p hp
  refine ⟨?_,?_,localGain_le_split t R a p.1.1 hp.1 hp.2.1⟩
  · have h₁ := evolution_ge (fun j => walk j p.1.1) hp.1 0
    have h₂ := initialOutput_vertical (anchor (output walk t)) p t R 0
    simp only [gain,output,walk_zero,sub_zero,anchor_zero,restrictedSecond] at h₁ h₂ ⊢
    linarith
  · rw [combine,gain_split walk _ hp.1 hp.2.1 hp.2.2 t t]
    exact add_le_add_right (initialOutput_le _ _ hp.2.1 t R 0) _

variable {V t : ℝ≥0} {R : ℕ} {p : ℝ≥0∞} {q H B δ : ℝ}

theorem initialOutput_error (hp : 1 ≤ p) (hq : 0 < q) (hH : 0 < H)
    (he : NormBound (sampleLaw V t) (gain walk t 0 - localGain t R (-H) 0) p δ)
    (hl : NormBound (sampleLaw V t) (localGain t R (-H) 0) (p * ENNReal.ofReal q) B) :
    NormBound (sampleLaw V t) (gain walk t 0 - initialOutput walk t R 0) p
      (δ + speed*t*(B/H)^q) := by
  apply error_of_fallback hp hq (mul_nonneg speed_pos.le t.coe_nonneg) hH he hl
    (initialOutput_integrable (walk_integrable V) t R 0).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_ae t)] with x hx
  have h₁ := initialOutput_vertical walk x t R 0
  rw [walk_zero,zero_sub] at h₁
  rw [walk_gain_zero]
  exact ⟨h₁,initialOutput_le _ x.1 hx t R 0,localGain_le_initial t R (-H) x.1 hx⟩

theorem restrictedSecond_error (hp : 1 ≤ p) (hq : 0 < q) (hH : 0 < H)
    (hg : ∀ i, Integrable (gain walk t i) (sampleLaw V t))
    (he : NormBound (sampleLaw V (t+t)) (gain walk (t+t) 0 - localGain (t+t) R (-H) 0) p δ)
    (hl : NormBound (sampleLaw V (t+t)) (localGain (t+t) R (-H) 0) (p * ENNReal.ofReal q) B) :
    NormBound (doubleLaw V t) (secondGain t - restrictedSecond t R) p
      (δ + 2*speed*t*(B/H)^q) := by
  have hu := ((hg 0).comp_fst (clocks t)).add (restrictedSecond_integrable hg R)
  have hs := error_of_fallback hp hq (show 0 ≤ 2*speed*t by have := speed_pos; positivity)
    hH (X := gain walk (t+t) 0 ∘ combine) (Y := localGain (t+t) R (-H) 0 ∘ combine)
    (he.comp (combine_law V t)) (hl.comp (combine_law V t)) hu.aestronglyMeasurable
    (restrictedSecond_bounds V t R (-H))
  apply hs.congr
  filter_upwards [secondGain_split V t] with x hx
  rw [Pi.sub_apply,hx]
  simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply,add_sub_add_left_eq_sub]

end Response

end
end KPZ
