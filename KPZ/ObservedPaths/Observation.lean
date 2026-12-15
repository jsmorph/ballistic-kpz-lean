module

public import KPZ.ObservedPaths.Clock

@[expose] public section

namespace KPZ.ObservedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Response Response.Exposure Response.Meeting

variable {x y z i j k : ℤ} {a b : Move} {w u p q : List Move} {r s : History}
  {B : Box} {ω : Slice} {t N : ℝ≥0} {ξ : Timeline} {n : ℕ}

open BoxBounds (clocksAt)
open RealMotion (Sound)

variable {J : Prices} {d : ℝ}

abbrev Cut (N : ℝ≥0) := Set.Iic N

abbrev Mark := ℤ × List ℤ

abbrev Observation (N : ℝ≥0) := Cut N → Mark

def Seen (J : Prices) (N : ℝ≥0) (t : Cut N) (ξ : Timeline) (m : Mark) :=
  ∃ x w p, Wins J x w (clocksAt ξ N) ∧ Before x w (clocksAt ξ t.val) p ∧ m = (x,key p)

variable {a b : Mark} {s : Cut N}

theorem Seen.unique (h : Seen J N s ξ a) (g : Seen J N s ξ b) : a = b := by
  obtain ⟨x,w,p,hw,hp,rfl⟩ := h
  obtain ⟨y,u,q,hu,hq,rfl⟩ := g
  obtain ⟨rfl,rfl⟩ := hw.unique hu
  rw [hp.unique hq]

open scoped Classical in
/-- At each cut the record includes every earlier encounter, with 0
for a stay and ±1 for a step to the left or right. -/
def record (J : Prices) (N : ℝ≥0) (ξ : Timeline) : Observation N := fun s =>
  if h : ∃ a, Seen J N s ξ a then h.choose else (0,[])

theorem Seen.eq (h : Seen J N s ξ a) : record J N ξ s = a := by
  have he : ∃ a, Seen J N s ξ a := ⟨_,h⟩
  rw [record,dite_eq_left he]
  exact he.choose_spec.unique h

theorem record_eq (hw : Wins J x w (clocksAt ξ N)) (hp : Before x w (clocksAt ξ s.val) p) :
    record J N ξ s = (x,key p) :=
  Seen.eq ⟨_,_,_,hw,hp,rfl⟩

theorem observed (h : Sound (clocksAt ξ)) (J : Prices) (N : ℝ≥0) :
    ∃ x w, Wins J x w (clocksAt ξ N) ∧
      ∀ s : Cut N, ∃ p, Before x w (clocksAt ξ s.val) p ∧ record J N ξ s = (x,key p) := by
  obtain ⟨x,w,hw⟩ := wins_exists (h.consistent _) (finiteDepth h N) J
  refine ⟨x,w,hw,fun s => ?_⟩
  obtain ⟨p,hp⟩ := before_exists h hw.optimum.2.1 (show (s.val:ℝ) ≤ N from s.property)
  exact ⟨p,hp,record_eq hw hp⟩

variable {X : Type*} [MeasurableSpace X] {P : X → Prices} {κ : X → Timeline}

theorem Exterior.seen (hP : Exterior P) (hκ : Measurable κ) (s : Cut N) (a : Mark) :
    MeasurableSet {ξ | Seen (P ξ) N s (κ ξ) a} := by
  simp only [Seen,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    (hP.wins ((measurable_clock _).comp hκ) _ _).inter
      (((measurable_before _ _ _).preimage ((measurable_clock _).comp hκ)).inter
        (MeasurableSet.const _))

theorem Exterior.measurable_record (hP : Exterior P) (hκ : Measurable κ) (N : ℝ≥0) :
    Measurable (fun ξ => record (P ξ) N (κ ξ)) := by
  apply Measurable.of_eval
  intro s
  apply measurable_to_countable
  intro ξ
  let a := record (P ξ) N (κ ξ) s
  have he : (fun ρ => record (P ρ) N (κ ρ) s) ⁻¹' {a} =
      {ρ | Seen (P ρ) N s (κ ρ) a} ∪
        ({ρ | ∃ b, Seen (P ρ) N s (κ ρ) b}ᶜ ∩ {ρ | (0,[]) = a}) := by
    ext ρ
    change record (P ρ) N (κ ρ) s = a ↔ Seen (P ρ) N s (κ ρ) a ∨
      (¬∃ b, Seen (P ρ) N s (κ ρ) b) ∧ (0,[]) = a
    constructor
    · intro hh
      by_cases h : ∃ b, Seen (P ρ) N s (κ ρ) b
      · exact Or.inl ((h.choose_spec.eq.symm.trans hh) ▸ h.choose_spec)
      exact Or.inr ⟨h,by rwa [record,dite_eq_right h] at hh⟩
    rintro (h|⟨h,ha⟩)
    · exact h.eq
    rwa [record,dite_eq_right h]
  change MeasurableSet ((fun ρ => record (P ρ) N (κ ρ) s) ⁻¹' {a})
  rw [he,Set.ofPred_exists]
  exact (hP.seen hκ s a).union
    ((MeasurableSet.iUnion (hP.seen hκ s)).compl.inter (MeasurableSet.const _))

theorem measurable_record (J : Prices) (N : ℝ≥0) : Measurable (record J N) :=
  (exterior_const J).measurable_record measurable_id N

end
end KPZ.ObservedPaths
