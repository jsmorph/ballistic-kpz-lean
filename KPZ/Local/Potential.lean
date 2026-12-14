module

public import KPZ.Local.Raw

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road

variable {f : Frame} {Λ n m : ℕ} {a b : Point} {r : Rule f} {l t : Label f} {β : ℝ}

def rawMark (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (ω : Inputs) :=
  raw Λ r (l.rule.site (shift a ω) 0) (shift a ω)

theorem raw_regular (Λ : ℕ) (r : Rule f) (x : ℤ) : Regular Λ (raw Λ r x) := by
  have hf : Regular Λ (fun ω => potential Λ (0,x) ω.1) :=
    ⟨(measurable_potential _ _).comp measurable_fst,
      (Road.bits_law Λ).integrable_comp_of_integrable (integrable_potential _ _)⟩
  exact (hf.sub (mark_regular _ _ _)).projected _

theorem rawMark_regular (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) :
    Regular Λ (rawMark Λ r l a) := by
  have hi := shift_law Λ a
  have h : Regular Λ (rawMark Λ r l 0) := by
    have hh := finite_choice (l.rule.measurable 0) (l.rule.finite_sites 0)
      (g := raw Λ r) (fun x => (raw_regular Λ r x).meas) (fun x => (raw_regular Λ r x).int)
    rw [show rawMark Λ r l 0 = fun ω => raw Λ r (l.rule.site ω 0) ω by
      funext ω; simp [rawMark]]
    exact ⟨hh.1,hh.2⟩
  have he : rawMark Λ r l a = rawMark Λ r l 0 ∘ shift a := by
    funext ω
    simp only [Function.comp_apply,rawMark,shift_zero]
  rw [he]
  exact ⟨h.meas.comp hi.measurable,hi.integrable_comp_of_integrable h.int⟩

theorem rawMark_uses (h : Scale f n m) (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) :
    Uses (box f a 100) (rawMark Λ r l a) := by
  intro ω η he
  have hx := (l.mark_site h a).1 ω η he
  simp only [Rule.atPoint,sub_self,add_left_inj] at hx
  rw [rawMark,rawMark,hx]
  apply raw_bits h
  intro p hp
  have hu := (box_shift f 0 a p 100).mpr hp
  rw [zero_add] at hu
  exact (he _ hu).1

theorem rawMark_origin (h : Scale f n m) (Λ : ℕ) (r : Rule f) (l : Label f) :
    project Λ (box f 0 100) (mark Λ l.rule 0 - mark Λ r (far f 0)) = rawMark Λ r l 0 := by
  funext ω
  rw [rawMark,shift_zero]
  apply integral_congr_ae
  refine ae_of_all _ fun η => ?_
  have hx := (l.mark_site h 0).1.fill ω η
  simp only [mark,Route.mark,Pi.sub_apply,hx]
  simp [Rule.atPoint]

theorem rawMark_eq (h : Scale f n m) (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) :
    project Λ (box f a 100) (mark Λ l.rule a - mark Λ r (far f a)) =ᵐ[inputs Λ]
      rawMark Λ r l a := by
  let F := mark Λ l.rule 0 - mark Λ r (far f 0)
  have hm : Measurable F := ((mark_regular _ _ _).sub (mark_regular _ _ _)).meas
  have he : mark Λ l.rule a - mark Λ r (far f a) =ᵐ[inputs Λ] F ∘ shift a := by
    filter_upwards [mark_shift Λ l.rule a 0,mark_shift Λ r a (far f 0)] with ω h₁ h₂
    rw [zero_add] at h₁
    rw [far_add,zero_add] at h₂
    simp only [F,Pi.sub_apply,Function.comp_apply,h₁,h₂,sub_sub_sub_cancel_right]
  apply (project_congr_ae _ he).trans
  refine ae_of_all _ fun ω => ?_
  have hh := project_shift Λ f a 0 100 hm ω
  rw [zero_add] at hh
  rw [hh]
  unfold F
  rw [rawMark_origin h]
  simp [rawMark]

theorem rawMark_small (hΛ : 0 < Λ) (h : Scale f n m) (hb : b ∈ box f a 1)
    (hr : r.mean Λ ≤ β) (hl : l.road.mean Λ ≤ β) (ht : t.road.mean Λ ≤ β) :
    Small Λ ((mark Λ l.rule a - rawMark Λ r l a) -
      (mark Λ t.rule b - rawMark Λ r t b)) (120600*β) := by
  apply (residual_near hΛ h hb hr hl ht).congr_ae
  · exact (((mark_regular _ _ _).sub (rawMark_regular _ _ _ _)).sub
      ((mark_regular _ _ _).sub (rawMark_regular _ _ _ _))).meas
  filter_upwards [rawMark_eq h Λ r l a,rawMark_eq h Λ r t b] with ω h₁ h₂
  simp only [residual,Pi.sub_apply,h₁,h₂]

end
end KPZ.Local
