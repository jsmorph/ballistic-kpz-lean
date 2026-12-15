module

public import KPZ.Exchange.Basic
public import KPZ.JointLaw.Basic

@[expose] public section

namespace KPZ.Exchange

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ : LineLaw} {P Q R : FieldLaw} {n m : ℕ} {s t r : Time}
  {p q y x z u δ D : ℝ} {f g : Line} {F G : Passage} {w : Pair}

open Flat (Double)
open TiltLaw (advance more)
variable {h : ℝ} {v : Double}

structure Capped (t : Time) (y u : ℝ) (w : Pair) : Prop where
  stable : localized t w
  optimum : ∃ z, |z| ≤ u ∧ offer t w y z = Profiles.evolve t w y

structure Near (r : Time) (u h : ℝ) (w : Pair) : Prop where
  stable : localized r w
  change : ∀ z, |z| ≤ u → |Profiles.evolve r w z - w.1 z| ≤ u*h/2
  optimum : ∀ z, |z| ≤ u → ∃ x,
    |x-z| ≤ 10*u*h^2 ∧ offer r w z x = Profiles.evolve r w z

structure Safe (s r t : Time) (p q y u h : ℝ) (v : Double) (F : Passage) : Prop where
  before : Capped t y u (full s p v.1,v.2)
  after : Capped t y u (Profiles.evolve r (full s p v.1,F),v.2)
  short : Near r u h (full s p v.1,F)
  common : Near r u h (full s q v.1,F)

def anchors (s t : Time) (p y u h : ℝ) (v : Double) :=
  {z : ℝ | |z| ≤ u ∧ through s t p y v ≤ offer t (full s p v.1,v.2) y z + u*h}

theorem compact_anchors (s t : Time) (p y u h : ℝ) (v : Double) :
    IsCompact (anchors s t p y u h v) := by
  apply (isCompact_Icc (a := -u) (b := u)).of_isClosed_subset
  · exact (isClosed_le continuous_abs continuous_const).inter
      (isClosed_le continuous_const
        ((continuous_offer continuous_const continuous_const continuous_const continuous_id).add
          continuous_const))
  exact fun _ hz => abs_le.mp hz.1

def surrogate (s t : Time) (p q y u h : ℝ) (v : Double) (g : Line) : ℝ :=
  sSup ((fun z => g z - full s q v.1 z + offer t (full s p v.1,v.2) y z) ''
    anchors s t p y u h v)

@[fun_prop] theorem continuous_surrogate (s t : Time) (p q y u h : ℝ) (v : Double) :
    Continuous (surrogate s t p q y u h v) := by
  apply IsCompact.continuous_sSup
    (f := fun (g : Line) z => g z - full s q v.1 z + offer t (full s p v.1,v.2) y z)
    (compact_anchors _ _ _ _ _ _ _)
  fun_prop

theorem Safe.lower (hs : Safe s r t p q y u h v F) :
    through s t p y v - u*h/2 ≤ middle s r t p y v F := by
  obtain ⟨z,hz,he⟩ := hs.before.optimum
  have hl := hs.after.stable.maximizes y |>.2 (mem_range_self z)
  have hc := (abs_le.mp (hs.short.change z hz)).1
  simp only [offer] at he hl
  unfold through middle
  linarith only [he,hl,hc]

theorem Safe.top (hs : Safe s r t p q y u h v F) :
    ∃ z ∈ anchors s t p y u h v,
      offer t (Profiles.evolve r (full s p v.1,F),v.2) y z = middle s r t p y v F ∧
      |middle s r t p y v F - through s t p y v| ≤ u*h/2 := by
  obtain ⟨z,hz,he⟩ := hs.after.optimum
  have hl := hs.before.stable.maximizes y |>.2 (mem_range_self z)
  have hc := (abs_le.mp (hs.short.change z hz)).2
  have hm := hs.lower
  refine ⟨z,⟨hz,?_⟩,he,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    simp only [offer,through,middle] at * <;> linarith only [he,hl,hc,hm]

theorem Safe.change (hs : Safe s r t p q y u h v F) :
    |middle s r t p y v F - through s t p y v| ≤ u*h/2 := by
  obtain ⟨_,_,_,h⟩ := hs.top
  exact h

theorem Safe.same (hs : Safe s r t p q y u h v F) (ha : JointLaw.LocalAgreement s t p q y u h v)
    (hz : z ∈ anchors s t p y u h v) :
    Profiles.evolve r (full s q v.1,F) z - full s q v.1 z =
      Profiles.evolve r (full s p v.1,F) z - full s p v.1 z := by
  have hm : ∀ x : ℝ, |x-z| ≤ 1 →
      TiltLaw.output s (linearDrift p) v.1 x + fieldAt v.2 0 t.val t.property x y ≤
      TiltLaw.output s (linearDrift p) v.1 z + fieldAt v.2 0 t.val t.property z y + u*h := by
    intro x _
    have hl := (hs.before.stable.maximizes y).2 (mem_range_self x)
    have hh := hz.2
    simp only [TiltLaw.output,update_eval,through,offer,full] at hl hh ⊢
    linarith only [hl,hh]
  obtain ⟨x,hx,he⟩ := hs.short.optimum z hz.1
  obtain ⟨x',hx',he'⟩ := hs.common.optimum z hz.1
  have hd : |z-z| ≤ 10*u*h^2 := by
    rw [sub_self,abs_zero]
    exact (abs_nonneg _).trans hx
  have h₁ := ha z hz.1 hm x z hx hd
  have h₂ := ha z hz.1 hm x' z hx' hd
  have h₃ := (hs.short.stable.maximizes z).2 (mem_range_self x')
  have h₄ := (hs.common.stable.maximizes z).2 (mem_range_self x)
  simp only [TiltLaw.output,update_eval,offer,full] at he he' h₁ h₂ h₃ h₄ ⊢
  linarith only [he,he',h₁,h₂,h₃,h₄]

theorem Safe.surrogate_eq (hs : Safe s r t p q y u h v F)
    (ha : JointLaw.LocalAgreement s t p q y u h v) :
    surrogate s t p q y u h v (Profiles.evolve r (full s q v.1,F)) =
      middle s r t p y v F := by
  have he (z : ℝ) (hz : z ∈ anchors s t p y u h v) :
      Profiles.evolve r (full s q v.1,F) z - full s q v.1 z + offer t (full s p v.1,v.2) y z =
      offer t (Profiles.evolve r (full s p v.1,F),v.2) y z := by
    rw [hs.same ha hz]
    simp only [offer]
    ring
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨z,hz,hx,_⟩ := hs.top
    exact ⟨z,hz,(he z hz).trans hx⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (he z hz).trans_le ((hs.after.stable.maximizes y).2 (mem_range_self z))

end

end KPZ.Exchange
