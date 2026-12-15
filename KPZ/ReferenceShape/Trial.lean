module

public import KPZ.ReferenceShape.Slopes

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}

theorem second {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {P : B → Prop} (h : Except (μ.prod ν) r (fun x => P x.2)) : Except ν r P := by
  have he : {x : A × B | ¬P x.2} = univ ×ˢ {y | ¬P y} := by ext; simp
  rwa [Comparison.Endpoint.Except,he,measureReal_prod_prod,probReal_univ,one_mul] at h

theorem joint_law (a b : Rate) :
    MeasurePreserving (fun w : Row × State => (w.1,w.2.2)) ((iid (stepLaw a)).prod (process b))
      (process a) :=
  (MeasurePreserving.id _).prod measurePreserving_snd

theorem initial_bound (w : State) (hi : i ∈ Icc (j-m) j) :
    walk i w.1 + Reference.point w.2 i m j ≤ Reference.height m w j := by
  simpa only [Reference.height,Reference.profile,add_zero] using point_lower (Reference.profile w.1 0) w.2 hi

theorem initial_max (m : ℕ) (w : State) (j : ℤ) :
    ∃ i ∈ Icc (j-m) j, Reference.height m w j = walk i w.1 + Reference.point w.2 i m j := by
  simpa only [Reference.height,Reference.profile,add_zero] using point_max (Reference.profile w.1 0) w.2 m j

namespace Tilt

variable (T : Tilt m j)

theorem low :
    Except (process T.rate) (2*T.error)
      (fun w => Reference.height m w j < T.center + 33*T.budget) := by
  have h := T.upper 0 1 (by norm_num) (by norm_num)
  rw [T.shifted_zero] at h
  norm_num at h
  exact h

theorem right_forced :
    Except ((iid (stepLaw T.rate)).prod (process (T.shifted 16))) T.error
      (fun w => Reference.height m (w.1,w.2.2) j < T.center + 33*T.budget →
        T.center + 64*T.budget ≤ Reference.height m w.2 j) := by
  have hf := T.toDirection.forced (a := T.shifted 16) (b := T.rate) T.pos
    (T.shifted_bulk 16) (by constructor <;> linarith [T.near.1,T.near.2])
    (by simp only [shifted]; ring) (Or.inl rfl)
  have ht := hf.pull (right_first (μ := iid (stepLaw T.rate)))
  refine ht.imp ?_
  rintro ⟨x,y,z⟩ hh hb
  obtain ⟨i,hi,he⟩ := initial_max m (splice y x,z) j
  change T.center + 64*m*T.step^2 + 2*m ≤ Reference.height m (splice y x,z) j + 2*m at hh
  rw [he] at hh
  dsimp only at hh hb ⊢
  rcases le_total 0 i with h|h
  · rw [walk_splice_right _ _ h] at hh
    unfold budget
    linarith only [hh,initial_bound (y,z) hi]
  rw [walk_splice_left _ _ h] at hh
  unfold budget at hb
  exfalso
  linarith only [hh,hb,initial_bound (x,z) hi,show 0 ≤ (m:ℝ)*T.step^2 by positivity]

theorem left_forced :
    Except ((iid (stepLaw T.rate)).prod (process (T.shifted (-16)))) T.error
      (fun w => Reference.height m (w.1,w.2.2) j < T.center + 33*T.budget →
        T.center + 64*T.budget ≤ Reference.height m w.2 j) := by
  have hf := T.toDirection.forced (a := T.rate) (b := T.shifted (-16)) T.pos
    (by constructor <;> linarith [T.near.1,T.near.2]) (T.shifted_bulk (-16))
    (by simp only [shifted]; ring) (Or.inr rfl)
  refine hf.imp ?_
  rintro ⟨x,y,z⟩ hh hb
  obtain ⟨i,hi,he⟩ := initial_max m (splice x y,z) j
  change T.center + 64*m*T.step^2 + 2*m ≤ Reference.height m (splice x y,z) j + 2*m at hh
  rw [he] at hh
  dsimp only at hh hb ⊢
  rcases le_total i 0 with h|h
  · rw [walk_splice_left _ _ h] at hh
    unfold budget
    linarith only [hh,initial_bound (y,z) hi]
  rw [walk_splice_right _ _ h] at hh
  unfold budget at hb
  exfalso
  linarith only [hh,hb,initial_bound (x,z) hi,show 0 ≤ (m:ℝ)*T.step^2 by positivity]

end Tilt

end
end KPZ.ReferenceShape
