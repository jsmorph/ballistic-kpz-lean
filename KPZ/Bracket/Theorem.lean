module

public import KPZ.Bracket.Scale

@[expose] public section

namespace KPZ.Bracket

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ ρ ν : LineLaw} {Q : FieldLaw} {τ : Time} {F : Passage} {f g : Line}
  {w : Pair} {a b c d x y z v p q r s t u ε δ B C D E K L R : ℝ}

open Drift.Parabola

def inc (f : Line) (y z : ℝ) := f z - f y

theorem inc_output (τ : Time) (p y z : ℝ) (w : Pair) :
    inc (TiltLaw.output τ (linearDrift p) w) y z =
      Profiles.evolve τ (w.1+linearDrift p,w.2) z -
      Profiles.evolve τ (w.1+linearDrift p,w.2) y := by
  simp [inc,TiltLaw.output,addDrift]

theorem Scale.sandwich (h : Scale τ r D E) (hl : Control τ E r w) (hr : Control τ E (-r) w)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (hz : |z| ≤ r) (hyz : y ≤ z) :
    inc (TiltLaw.output τ (linearDrift (-D)) w) y z ≤
        fieldAt w.2 0 τ.val τ.property x z - fieldAt w.2 0 τ.val τ.property x y ∧
      fieldAt w.2 0 τ.val τ.property x z - fieldAt w.2 0 τ.val τ.property x y ≤
        inc (TiltLaw.output τ (linearDrift D) w) y z := by
  obtain ⟨a,ha,he⟩ := h.negative hl (abs_le.mp hz).2
  obtain ⟨b,hb,hf⟩ := h.high hr (abs_le.mp hy).1
  have hax := ha.trans ((neg_le_neg h.radius).trans (abs_le.mp hx).1)
  have hxb := (abs_le.mp hx).2.trans (h.radius.trans hb)
  have hi := ((hl.2.1.linear (-D)).maximizes y).2 (mem_range_self a)
  have hj := ((hr.2.1.linear D).maximizes z).2 (mem_range_self b)
  rw [inc_output,inc_output]
  simp only [Stationary.Maximizer,offer,addDrift] at he hf hi hj
  constructor
  · linarith only [he,hi,hl.1 0 τ.val τ.property a x y z hax hyz]
  · linarith only [hf,hj,hl.1 0 τ.val τ.property x b y z hxb hyz]

theorem sandwich (hn : Normalized σ Q) (ha : 0 < a) (hb : a ≤ b) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ r : ℝ, 1 ≤ r → ∀ τ : Time, τ.val ∈ Icc a b →
      Except (σ.prod Q : Measure Pair) (C*exp (-r)) (fun w =>
        ∀ x y z : ℝ, |x| ≤ r → |y| ≤ r → |z| ≤ r → y ≤ z →
        inc (TiltLaw.output τ (linearDrift (-(C*r^p))) w) y z ≤
            fieldAt w.2 0 τ.val τ.property x z - fieldAt w.2 0 τ.val τ.property x y ∧
          fieldAt w.2 0 τ.val τ.property x z - fieldAt w.2 0 τ.val τ.property x y ≤
            inc (TiltLaw.output τ (linearDrift (C*r^p)) w) y z) := by
  obtain ⟨C,p,hC,hp,h⟩ := scales hn ha hb
  refine ⟨C,p,hC,hp,fun r hr τ ht => ?_⟩
  obtain ⟨E,he,hc⟩ := h r hr τ ht
  rw [show C*exp (-r) = C/2*exp (-r) + C/2*exp (-r) by ring]
  exact ((hc r).and (hc (-r))).imp (fun w hw _ _ _ => he.sandwich hw.1 hw.2)

theorem coupled (hn : Normalized σ Q) (ha : 0 < a) (hb : a ≤ b) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ r : ℝ, 1 ≤ r → ∀ τ : Time, τ.val ∈ Icc a b →
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {f g : Ω → Line}, MeasurePreserving f μ σ → MeasurePreserving g μ σ →
      Except (μ.prod (Q : Measure Passage)) (C*exp (-r)) (fun w =>
        ∀ q y z : ℝ, |q| ≤ r → |y| ≤ r → |z| ≤ r → y ≤ z →
          inc (TiltLaw.output τ (linearDrift q) (f w.1,w.2)) y z ≤
            inc (TiltLaw.output τ (linearDrift (C*r^p)) (g w.1,w.2)) y z) := by
  obtain ⟨C,p,hC,hp,h⟩ := scales hn ha hb
  refine ⟨C,p,hC,hp,fun r hr τ ht Ω m μ hμ f g hf hg => ?_⟩
  obtain ⟨E,he,hc⟩ := h r hr τ ht
  have hl := (hc r).pull (hf.prod (MeasurePreserving.id _))
  have hu := (hc (-r)).pull (hg.prod (MeasurePreserving.id _))
  rw [show C*exp (-r) = C/2*exp (-r) + C/2*exp (-r) by ring]
  apply (hl.and hu).imp
  intro w hw q y z hq hy hz hyz
  obtain ⟨x,hx,h₁⟩ := he.low hw.1 hq (abs_le.mp hz).2
  obtain ⟨u,hu,h₂⟩ := he.high hw.2 (abs_le.mp hy).1
  rw [inc_output,inc_output]
  exact Stationary.increments hw.1.1 hyz (hw.1.2.1.linear q) (hw.2.2.1.linear _)
    h₁ h₂ (hx.trans hu)

end
end KPZ.Bracket
