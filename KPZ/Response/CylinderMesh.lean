module

public import KPZ.Response.CylinderAvoid
public import KPZ.Response.CylinderDiameter
public import KPZ.Response.InteriorCuts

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

open Calibration Fields Diameter
open Ramp (Prices)

variable {n : ℕ} {t r : ℝ≥0} {i : Fin n} {E B : Box} {P : Prices} {L Z W : ℝ}
  {v : Sequence n} {x : ℤ} {w : Itinerary n} {p q : History}

def dates (t : ℝ≥0) (n : ℕ) (i : Fin (n+1)) := i.val*t

def panels (E : Box) (t : ℝ≥0) (n : ℕ) (y : Input) :=
  Meeting.pieces (dates t n) E (timeline y)

theorem dates_mono (ht : 0 < t) (n : ℕ) : StrictMono (dates t n) :=
  fun _ _ h => mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) ht

theorem panels_law (E : Box) (ht : 0 < t) (n : ℕ) :
    MeasurePreserving (panels E t n) law (Ramp.law E t n) := by
  have h := (Meeting.pieces_law (dates_mono ht n) E).comp timeline_law
  have hh : Meeting.spans (dates t n) = fun _ => t := by
    funext i
    simp [Meeting.spans,dates,Nat.cast_add,add_mul]
  rw [hh] at h
  exact h

theorem before (h : r = n*t) (i : Fin n) :
    dates t n i.castSucc + t ≤ r := by
  have hi : (i.val:ℝ≥0)+1 ≤ n := by exact_mod_cast i.isLt
  simpa [dates,h,add_mul] using mul_le_mul_of_nonneg_right hi t.coe_nonneg

theorem panels_at (E : Box) (ht : 0 < t) (hr : r = n*t) (i : Fin n) :
    ∀ᵐ y ∂law, Meeting.initial (panels E t n y) i.castSucc = read y 0 (dates t n i.castSucc) E ∧
      joined (panels E t n y) =
        read y 0 (dates t n i.castSucc) E ++ read y (dates t n i.castSucc) r E := by
  let a := dates t n i.castSucc
  have h₀ : dates t n 0 = 0 := by simp [dates]
  have h₁ : dates t n (Fin.last n) = r := by simp [dates,hr]
  have ha : a ≤ r := (dates_mono ht n).monotone (Fin.le_last _ ) |>.trans_eq h₁
  have hl := timeline_law.quasiMeasurePreserving
  filter_upwards [hl.ae (Meeting.initial_pieces (dates_mono ht n) i.castSucc),
    hl.ae (Meeting.pieces_joined (dates_mono ht n) h₀ h₁),
    hl.ae (concat a.coe_nonneg (NNReal.coe_le_coe.mpr ha))] with y hy he hg
  refine ⟨?_,(he E).trans (congrFun hg E)⟩
  specialize hy E
  rw [h₀,NNReal.coe_zero] at hy
  exact hy

theorem Candidate.positioned (h : Candidate P B Z (P.maximum (joined v)-L) v x w)
    (hp : Meeting.initial v i.castSucc = p) (hv : joined v = p++q) :
    Positioned P B Z L p q (Exposure.site x w i) := by
  let f := Meeting.initial w i.castSucc
  let g := ((List.ofFn w).drop i.val).flatten
  have h₁ : joined w = f++g := by
    rw [show f = ((List.ofFn w).take i.val).flatten from rfl,
      show g = ((List.ofFn w).drop i.val).flatten from rfl,
      ← List.flatten_append,List.take_append_drop]
    rfl
  have hf : Path p x f := hp ▸ Meeting.initial_path h.follows i.castSucc
  have hw := h.follows.path
  rw [hv,h₁] at hw
  have hg : Path q (endpoint x f) g := by
    obtain ⟨m,k,he,hm,hk⟩ := hw.split
    obtain ⟨rfl,rfl⟩ := matching_prefix hf hm he
    exact hk
  obtain ⟨c,hc,hh⟩ := h.high
  rw [hv,h₁] at hh
  rw [h₁] at hc
  refine ⟨x,f,g,hf,rfl,hg,⟨hw,c,hc,by linarith only [hh]⟩,?_,?_⟩
  · rw [← h₁]
    exact h.insideBox
  rw [← h₁]
  exact h.score_ge

def wide (P : Prices) (B : Box) (Z L W : ℝ) : Set (Sequence n) :=
  {v | ¬guard P B Z (P.maximum (joined v)-L) W v}

theorem wide_probability {ε : ℝ} (ht : 0 < t) (hr : r = n*t)
    (h : ∀ a : ℝ≥0, a+t ≤ r → ((historyLaw E a).prod (historyLaw E (r-a))).real
      (spread P B Z L W) ≤ ε) :
    (Ramp.law E t n).real (wide P B Z L W) ≤ n*ε := by
  let F (i : Fin n) := {y | halves y E r (dates t n i.castSucc) ∈ spread P B Z L W}
  have hf (i : Fin n) : law.real (F i) ≤ ε := by
    have ha : dates t n i.castSucc ≤ r := (le_add_of_nonneg_right t.coe_nonneg).trans
      (before hr i)
    have hh := h _ (before hr i)
    rw [← (halves_law ha E).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet] at hh
    exact hh
  rw [← (panels_law E ht n).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  apply le_trans _ (show law.real (⋃ i, F i) ≤ n*ε from
    (measureReal_iUnion_fintype_le F).trans ((Finset.sum_le_sum (fun i _ => hf i)).trans_eq
      (by simp)))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ae_all_iff.mpr (panels_at E ht hr)] with y hy h'
  by_contra hn
  apply h'
  rintro _ ⟨x,w,hw,rfl⟩ _ ⟨z,u,hu,rfl⟩ i _
  exact le_of_not_gt fun he => hn (Set.mem_iUnion.mpr ⟨i,_,_,
    hw.positioned (hy i).1 (hy i).2,hu.positioned (hy i).1 (hy i).2,he⟩)

end Cylinder

end Coordinates

end Response

end
end KPZ
