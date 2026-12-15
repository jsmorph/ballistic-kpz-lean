module

public import KPZ.Geodesics.Realization
public import KPZ.Comparison.Perturb.Theorem
public import KPZ.Fields.Planar

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

open Real Intrinsic Intervals Calibration Fields
open Comparison Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {W A : ℕ → ℝ} {k l : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T J : ℝ≥0}
  {i j m o : ℤ} {n : ℕ} {ρ : Timeline}

def gridTimes := range fun i : ℤ => (i:ℝ)

theorem mem_grid (i : ℤ) : (i:ℝ) ∈ gridTimes := ⟨i,rfl⟩

theorem countable_grid : gridTimes.Countable := countable_range _

def Planar (ρ : Timeline) :=
  ∀ s t : ℤ, ∀ i j m o : ℤ, i ≤ j → m ≤ o →
    passageScore i o (ρ (s,t)) + passageScore j m (ρ (s,t)) ≤
      passageScore i m (ρ (s,t)) + passageScore j o (ρ (s,t))

theorem planar : ∀ᵐ ρ ∂process, Planar ρ :=
  ae_all_iff.mpr fun s => ae_all_iff.mpr fun t =>
    (clock_law s t).quasiMeasurePreserving.ae (planar_ae _)

structure Regular (N : ℝ≥0) (D R C p r L : ℝ) (ρ : Timeline) : Prop where
  order : Planar ρ
  coherent : Coherent gridTimes ρ
  feasible : ∀ {s t : ℝ} {i o : ℤ}, Compact gridTimes N D s t i o → L ≤ duration s t →
    reaches false (ρ (s,t)) i o
  localized : Localized gridTimes N D R ρ
  motion : Moving D C p gridTimes N r ρ

theorem regular (h : Hypotheses) (hD : 1 ≤ D) :
    ∃ C p H G B F : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ 1 ≤ H ∧ 1 ≤ G ∧ 1 ≤ B ∧ 1 ≤ F ∧
      ∀ N : ℝ≥0, 1 ≤ N → ∀ r : ℝ, 1 ≤ r →
        Except process (C*exp (-r)) (Regular N D (H*r^G) C p r (B*(r+log (2+D))^F)) := by
  have hq : Cone (1/2) := ⟨by norm_num,by norm_num⟩
  obtain ⟨X,ε,κ,hs,hw⟩ := choose_step h.angle h.loss hq
  obtain ⟨E,G,H,hE,hG,hH,he⟩ := region h hq le_rfl hs.pos (by linarith only [hs.small]) hD
  obtain ⟨C,p,hC,hp,hm⟩ := moving (H := H) h hs le_rfl hw hD hE hG
  have hd := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ D+D) hD
  obtain ⟨B,F,hB,hF,hb⟩ := Perturb.long_price (A := D) (H := H) h hq le_rfl
    (by linarith only [hs.small]) hE hG hd (le_refl (0:ℝ))
  refine ⟨C,p,H,G,B,F,hE.trans hC,hG.trans hp,hH,hG,hB,hF,?_⟩
  intro N hn r hr
  obtain ⟨V,hV,h₀,h₁⟩ := stable countable_grid κ
  apply ((he V hV N hn r hr).mono (mul_le_mul_of_nonneg_right hC (exp_pos _).le)).eventually
  filter_upwards [planar] with ρ ho hv
  have hn' := zero_lt_one.trans_le hn
  have hc : Coherent gridTimes ρ := ⟨fun ha hd => hv.coherent.wait (h₀ ha) (h₀ hd),
    fun ha hd he => hv.coherent.join (h₀ ha) (h₀ hd) (h₀ he)⟩
  refine ⟨ho,hc,?_,?_,Moving.restrict (hm h₁ hv) h₀⟩
  · intro s t i o h₂ h₃
    have hs' : Compact V N D s t i o := ⟨h₂.toSlab.mono h₀,h₂.long,h₂.leftSite,h₂.rightSite⟩
    have h₄ : bracket N (duration s t) r ≤ r+log (2+D) := by
      have ht := NNReal.coe_pos.mpr h₂.duration_pos
      have hh : (N:ℝ)/duration s t ≤ D := (div_le_iff₀ ht).mpr
        (by rw [span h₂.time.le]; exact h₂.long)
      exact add_le_add_right (Real.log_le_log (by positivity) (add_le_add_right hh _)) _
    exact (hb hv hs'.toSlab (o := o) (.inl (Perturb.near_compact hv hs').1) h₄ h₃
      (by simpa using h₂.width hD hn')).1
  intro a d i o h₂
  obtain ⟨hi,ho,hp⟩ := hv.localized (h₂.mono h₀)
  exact ⟨hi,ho,fun u hu => hp u (h₀ hu)⟩

end
end KPZ.Geodesics
