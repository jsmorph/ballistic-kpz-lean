module

public import KPZ.Response.CappedTracking
public import KPZ.Response.PairInsert
public import KPZ.Response.ProbePath

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Cylinder

open Exposure
open scoped ENNReal

open Coarse
open Ramp (Prices)

variable {n : ℕ} {P : Prices} {B : Box} {Z L T : ℝ} {x : ℤ} {r s : Sequence n}
  {w u : Itinerary n}

theorem Grows.joined (h : Grows r s) :
    (Exposure.joined r).Sublist (Exposure.joined s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [joined_succ,joined_succ]
    exact (h 0).append (ih fun i => h i.succ)

theorem lift_itinerary (h : Follows x w r) (hrs : Grows r s) :
    ∃ u, Follows x u s ∧ Exposure.site x u = Exposure.site x w ∧ Lift x (joined w) (joined u) := by
  induction n generalizing x with
  | zero => exact ⟨w,fun i => i.elim0,rfl,.refl _ _⟩
  | succ n ih =>
    obtain ⟨h₀,h₁⟩ := follows_succ.mp h
    obtain ⟨p,hp,hl⟩ := lift_single h₀ (hrs 0)
    obtain ⟨v,hv,he,hv'⟩ := ih h₁ (show Grows (Fin.tail r) (Fin.tail s) from fun i => hrs i.succ)
    refine ⟨Fin.cons p v, follows_succ.mpr ?_,?_,?_⟩
    · simp only [Fin.cons_zero,Fin.tail_cons]
      exact ⟨hp,hl.endpoint_eq.symm ▸ hv⟩
    · ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        rw [site_succ,site_succ,Fin.cons_zero,hl.endpoint_eq,Fin.tail_cons,he]
    rw [joined_succ,joined_succ,Fin.cons_zero,Fin.tail_cons]
    refine ⟨by rw [endpoint_append,endpoint_append,hl.endpoint_eq,hv'.endpoint_eq],?_,?_⟩
    · rw [score_append,score_append]
      exact Nat.add_le_add hl.gain hv'.gain
    intro D hd
    apply inside_join (hl.confines D hd.append.1)
    rw [hl.endpoint_eq]
    exact hv'.confines D hd.append.2

structure Candidate (P : Prices) (B : Box) (Z T : ℝ) (r : Sequence n)
    (x : ℤ) (w : Itinerary n) : Prop where
  follows : Follows x w r
  insideBox : inside B x (joined w)
  score_ge : Z ≤ score (joined w)
  high : ∃ p, P.pay x (endpoint x (joined w)) p ∧ T ≤ p + score (joined w)

def contenders (P : Prices) (B : Box) (Z T : ℝ) (r : Sequence n) : Set (Fin n → ℤ) :=
  {a | ∃ x w, Candidate P B Z T r x w ∧ Exposure.site x w = a}

theorem Candidate.mem (h : Candidate P B Z T r x w) : Exposure.site x w ∈ contenders P B Z T r :=
  ⟨x,w,h,rfl⟩

theorem Candidate.bound (h : Candidate P B Z T r x w) :
    T ≤ P.maximum (joined r) := by
  obtain ⟨p,hp,he⟩ := h.high
  exact he.trans (Prices.offer hp h.follows.path)

theorem Candidate.site_mem (h : Candidate P B Z T r x w) (i : Fin n) : Exposure.site x w i ∈ B :=
  (Ramp.cuts_visits x w i.castSucc).mem h.insideBox

theorem Candidate.lower (h : Candidate P B Z T r x w) (hl : L ≤ T) :
    Candidate P B Z L r x w := by
  obtain ⟨p,hp,he⟩ := h.high
  exact {h with high := ⟨p,hp,hl.trans he⟩}

theorem contenders_grow (h : Grows r s) : contenders P B Z T r ⊆ contenders P B Z T s := by
  rintro _ ⟨x,w,hw,rfl⟩
  obtain ⟨v,hv,he,hl⟩ := lift_itinerary hw.follows h
  have hs : (score (joined w) : ℝ) ≤ score (joined v) := Nat.cast_le.mpr hl.gain
  obtain ⟨p,hp,hh⟩ := hw.high
  rw [← hl.endpoint_eq] at hp
  exact ⟨x,v,⟨hv,hl.confines _ hw.insideBox,hw.score_ge.trans hs,
    p,hp,hh.trans (add_le_add le_rfl hs)⟩,he⟩

end Cylinder

end Coordinates

end Response

end
end KPZ
