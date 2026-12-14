module

public import KPZ.Local.Label

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road

variable {Λ n m R : ℕ} {f g : Frame} {a : Point} {F G : Inputs → ℝ}

theorem project_congr_ae (S : Set Point) (h : F =ᵐ[inputs Λ] G) :
    project Λ S F =ᵐ[inputs Λ] project Λ S G := by
  have he := (fill_law Λ S).quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod he] with ω hω
  exact integral_congr_ae hω

theorem shift_fill (f : Frame) (a b : Point) (R : ℕ) (ω η : Inputs) :
    shift a (fill (box f (b+a) R) ω η) = fill (box f b R) (shift a ω) (shift a η) := by
  classical
  rw [fill_eq,fill_eq]
  refine Prod.ext ?_ ?_
  · funext j x
    change (if (j+a.1,x+a.2) ∈ box f (b+a) R then ω.1 (j+a.1) (x+a.2)
      else η.1 (j+a.1) (x+a.2)) = _
    rw [show (j+a.1,x+a.2) = (j,x)+a by rfl,box_shift]
    rfl
  · funext p
    change (if p+a ∈ box f (b+a) R then ω.2 (p+a) else η.2 (p+a)) = _
    rw [box_shift]
    rfl

theorem project_shift (Λ : ℕ) (f : Frame) (a b : Point) (R : ℕ) (h : Measurable F) (ω : Inputs) :
    project Λ (box f (b+a) R) (F ∘ shift a) ω =
      project Λ (box f b R) F (shift a ω) := by
  have hg : Measurable (fun η => F (fill (box f b R) (shift a ω) η)) :=
    h.comp ((fill_law Λ _).measurable.comp measurable_prodMk_left)
  simp only [project,Function.comp_apply,shift_fill]
  exact integral_preserving (shift_law Λ a) hg

theorem mark_shift (Λ : ℕ) (r : Rule g) (a b : Point) :
    (fun ω => mark Λ r b (shift a ω)) =ᵐ[inputs Λ]
      fun ω => mark Λ r (b+a) ω - potential Λ a ω.1 := by
  have h : ∀ᵐ z ∂world Λ, ∀ p : Point,
      potential Λ p (translate a z) = potential Λ (p+a) z - potential Λ a z :=
    ae_all_iff.mpr fun p => potential_translate Λ p _
  filter_upwards [(Road.bits_law Λ).quasiMeasurePreserving.ae h] with ω hw
  simp only [mark,Route.mark,Rule.atPoint,shift_shift,sub_self,
    show (shift a ω).1 = translate a ω.1 by rfl,hw]
  congr 3
  ext <;> simp [add_assoc]

theorem Label.mark_flip (Λ : ℕ) (l : Label f) (a : Point) :
    (fun ω => mark Λ l.flip.rule (mirror a) (Road.flip ω)) =ᵐ[inputs Λ] mark Λ l.rule a := by
  have h : ∀ᵐ z ∂world Λ, ∀ p : Point, potential Λ p (reflect z) = potential Λ (mirror p) z :=
    ae_all_iff.mpr fun p => potential_reflect Λ p
  filter_upwards [(Road.bits_law Λ).quasiMeasurePreserving.ae h] with ω hw
  simp only [mark,Route.mark,l.site_flip,show (Road.flip ω).1 = reflect ω.1 by rfl,hw]
  simp only [mirror,neg_neg]

def raw (Λ : ℕ) (r : Rule f) (x : ℤ) : Inputs → ℝ :=
  project Λ (box f 0 100) (fun η => potential Λ (0,x) η.1 - mark Λ r (far f 0) η)

theorem raw_measurable (Λ : ℕ) (r : Rule f) (x : ℤ) : Measurable (raw Λ r x) := by
  apply project_measurable
  exact ((measurable_potential _ _).comp measurable_fst).sub (mark_regular _ _ _).meas

theorem raw_bits (h : Scale f n m) (Λ : ℕ) (r : Rule f) (x : ℤ) (ω η : Inputs)
    (he : ∀ p ∈ box f 0 100, bit p ω = bit p η) : raw Λ r x ω = raw Λ r x η := by
  let S := box f 0 100
  let b := far f 0
  have hs : Uses Sᶜ (fun ω => (r.atPoint b).site ω b.1) := by
    have hc := scale_controls h r (mem_box h.drift.le b 1) b.1 (by omega) (by omega)
    exact hc.1.mono ((box_mono h.drift.le (by decide : 30 ≤ 40)).trans
      (far_outside (layers_pos h) 0))
  apply integral_congr_ae
  refine ae_of_all _ fun ξ => ?_
  have hv : (fill S ω ξ).1 = (fill S η ξ).1 := by
    funext j y
    by_cases hxy : (j,y) ∈ S
    · exact (fill_inside hxy ω ξ).1.trans ((he _ hxy).trans (fill_inside hxy η ξ).1.symm)
    exact (fill_outside hxy ω ξ).1.trans (fill_outside hxy η ξ).1.symm
  have hw : (r.atPoint b).site (fill S ω ξ) b.1 = (r.atPoint b).site (fill S η ξ) b.1 :=
    hs _ _ fun p hp => by simp [Agree,fill_eq,show p ∉ S from hp]
  change potential Λ (0,x) (fill S ω ξ).1 -
    potential Λ (b.1,(r.atPoint b).site (fill S ω ξ) b.1) (fill S ω ξ).1 = _
  rw [hv,hw]
  rfl

theorem raw_bounded (h : Scale f n m) (Λ : ℕ) (r : Rule f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : Inputs) (x : ℤ), |x| ≤ f.drift → |raw Λ r x ω| ≤ C := by
  classical
  let S := box f 0 100
  let I := Set.Icc (-f.drift) f.drift
  let := (box_finite f 0 100).fintype
  let := (Set.finite_Icc (-f.drift) f.drift).fintype
  let η : (S → Bool) → Inputs := fun b =>
    (fun j y => if h : (j,y) ∈ S then b ⟨(j,y),h⟩ else false,fun _ _ => 0)
  obtain ⟨C,hC⟩ := (Set.finite_range (fun q : (S → Bool) × I => |raw Λ r q.2.val (η q.1)|)).bddAbove
  refine ⟨max C 0,le_max_right _ _,fun ω x hx => ?_⟩
  let b := fun p : S => bit p.val ω
  rw [raw_bits h Λ r x ω (η b) (by
    intro p hp
    simp [η,b,bit,show p ∈ S from hp])]
  exact (hC ⟨(b,⟨x,abs_le.mp hx⟩),rfl⟩).trans (le_max_left _ _)

end
end KPZ.Local
