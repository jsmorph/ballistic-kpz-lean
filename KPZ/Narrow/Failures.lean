module

public import KPZ.Narrow.Sites
public import KPZ.Realize.Box
public import KPZ.Hull.Roads

@[expose] public section

namespace KPZ.Narrow

open MeasureTheory Set Filter Penalty Road Local Junction KPZ.Lattice
open scoped Classical
noncomputable section

variable {x y z : Point} {f : Point → ℝ} {w : List Point}
  {c : Setup} {J P T : ℕ} {ω : Inputs} {K A : ℝ}

namespace Grid

variable (g : Grid)

open Activation Trials Tests

variable {p ε : ℝ} {F : Filter ℕ} {C : ℕ → Setup}

def cross (c : Setup) (P : ℕ) :=
  cheap c P (6*g.run) (finish g.run 0) g.a

def gap (c : Setup) (P : ℕ) (z : Point) :=
  shift (c.base (g.base z)) ⁻¹' (g.cross c P)ᶜ

def large (c : Setup) (P T : ℕ) (A : ℝ) (z : Point) :=
  ⋃ x : ↥(ball (g.base z) g.b), {ω | A < c.saving P T x.val ω}

def failure (c : Setup) (P T : ℕ) (A : ℝ) (z : Point) :=
  g.gap c P z ∪ g.large c P T A z

def zone (c : Setup) := Access.frameBox c g.b g.a 10 (span g.m)
def reach := 2*Access.padding 10 (span g.m)

theorem cross_event (c : Setup) (P : ℕ) :
    Event (box c.f (c.base 0) (6*g.run+g.run+nodeRadius P)) (g.cross c P) := by
  have hh := cheap_event c P (R := 6) (t := g.run) (j := 0) (by simp) g.a
  exact hh.mono inter_subset_right

theorem gap_event (c : Setup) (ha : nodeRadius P ≤ g.a) (z : Point) :
    Event (g.zone c z) (g.gap c P z) := by
  have h := (g.cross_event c P).compl
  refine ⟨h.meas.preimage (shift_law c.Λ _).measurable,?_⟩
  have hu := moved_uses (c.base (g.base z)) h.uses
  rw [moved_box] at hu
  apply hu.mono
  have he := Access.padding_le (R := 10) (T := g.b) (B := g.a) (Q := span g.m)
    le_rfl (show g.run ≤ g.b by have := g.run_bounds; omega)
  exact box_mono c.drift.le (by omega)

theorem large_event (c : Setup) (ha : savingRadius P T ≤ g.a) (z : Point) (A : ℝ) :
    Event (g.zone c z) (g.large c P T A z) := by
  have hf (x : ↥(ball (g.base z) g.b)) :
      Event (g.zone c z) {ω | A < c.saving P T x.val ω} := by
    have h := c.saving_uses P T x.val
    have he := Access.padding_le (R := 10) (T := g.b) (B := g.a) (Q := span g.m)
      le_rfl le_rfl
    refine ⟨measurableSet_lt measurable_const (c.saving_measurable _ _ _),?_⟩
    apply (h.comp (fun t => A < t)).mono
    exact Access.into_frame (mem_ball.mp x.prop) (by omega)
  exact (Event.union hf).mono (iUnion_subset fun _ => Subset.rfl)

theorem failure_event (c : Setup) (ha : savingRadius P T ≤ g.a) (A : ℝ) (z : Point) :
    Event (g.zone c z) (g.failure c P T A z) :=
  Access.event_union (g.gap_event c (by unfold savingRadius at ha; omega) z)
    (g.large_event c ha z A)

theorem large_prob (c : Setup) (hs : Spacing J P) (ht : 0 < T) (ha : 0 < A) (z : Point) :
    (inputs c.Λ).real (g.large c P T A z) ≤
      (((2*g.b+1)^2:ℕ):ℝ)*savingBound J P T/A^2 := by
  apply (measureReal_iUnion_fintype_le _).trans
  have h (x : ↥(ball (g.base z) g.b)) :
      (inputs c.Λ).real {ω | A < c.saving P T x.val ω} ≤ savingBound J P T/A^2 :=
    le_trans (measureReal_mono fun ω h => (show A < c.saving P T x.val ω from h).le) (c.saving_tail hs ht x.val ha)
  apply (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans
  rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,ball_size,mul_div_assoc]

theorem gap_prob (c : Setup) (P : ℕ) (z : Point) :
    (inputs c.Λ).real (g.gap c P z) = (inputs c.Λ).real (g.cross c P)ᶜ :=
  (shift_law _ _).measureReal_preimage (g.cross_event c P).meas.compl.nullMeasurableSet

theorem travel {g : Grid} (h : ω ∉ g.gap c P z) :
    Travel c P ω (g.base z) (g.stop z) g.a (c.square (g.base z) (6*g.run)) := by
  have hh : shift (c.base (g.base z)) ω ∈ g.cross c P := not_not.mp h
  have he : finish g.run 0 + g.base z = g.stop z := by
    ext <;> simp [finish,stop,future,add_comm]
  rw [← he]
  exact Travel.move hh

theorem no_large {g : Grid} (h : ω ∉ g.large c P T A z) (hx : g.Middle z x) :
    c.saving P T x ω ≤ A := by
  exact le_of_not_gt fun hh => h (mem_iUnion.mpr ⟨⟨x,hx.near⟩,hh⟩)

end Grid

end
end KPZ.Narrow
