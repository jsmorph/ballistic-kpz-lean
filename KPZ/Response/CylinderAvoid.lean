module

public import KPZ.Response.CylinderCandidates
public import KPZ.Response.ChosenEndpoints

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

open Calibration
open Ramp (Prices)

variable {n : ℕ} {P : Prices} {B : Box} {R Z L H T : ℝ} {t : ℝ≥0}
  {r : Sequence n}

private theorem observe {x : ℤ} {w : List Move} {v : History} (h : Path v x w) :
    ∃ s, Path s x w ∧ Rings.Separate v s (unobserved x w v) := by
  induction h with
  | nil => exact ⟨[],.nil _,.nil⟩
  | skip hi _ ih =>
    obtain ⟨s,hs,hd⟩ := ih
    rw [unobserved_skip hi]
    exact ⟨s,hs,.right _ hd⟩
  | act a _ ih =>
    obtain ⟨s,hs,hd⟩ := ih
    simp only [unobserved,ite_true]
    exact ⟨_,.act a hs,.left _ hd⟩

def guard (P : Prices) (B : Box) (Z T R : ℝ) (r : Sequence n) : Prop :=
  Thin (contenders P B Z T r) Finset.univ R

def miss (P : Prices) (B : Box) (Z T : ℝ) (r : Sequence n) : Prop :=
  ∃ x w y u, Candidate P B Z T r x w ∧ Candidate P B Z T r y u ∧
    ¬Meets x (joined w) y (joined u) (joined r)

def trace (P : Prices) (B : Box) (Z T R H : ℝ) (t : ℝ≥0) :
    Set (Sequence n × Sequence n) :=
  {p | (contenders P B Z T p.1).Nonempty ∧
    Tracks B (contenders P B Z T p.1) Finset.univ R H t p.2}

theorem trace_upper (P : Prices) (B : Box) (Z T R H : ℝ) (t : ℝ≥0) :
    Upper (trace (n := n) P B Z T R H t) :=
  fun _ _ h h' hp =>
    ⟨hp.1.mono (contenders_grow h),hp.2.mono (contenders_grow h) h'⟩

theorem miss_disjoint (h : miss P B Z T r) (hg : guard P B Z T R r)
    (hz : (n:ℝ)*(speed*t) - H ≤ Z) :
    r ∈ disjoint (trace P B Z T R H t) := by
  obtain ⟨x,w,y,u,hw,hu,hm⟩ := h
  choose a ha hd using fun i => observe (hw.follows i)
  let b := missed (Exposure.site x w) w r
  have hb : Follows y u b := fun i => avoiding (hw.follows i) (hu.follows i)
    (fun h => hm (Meeting.meet_joined hw.follows hu.follows i h))
  have hc : Candidate P B Z T a x w := {hw with follows := ha}
  refine ⟨(a,b),⟨⟨_,hc.mem⟩,?_⟩,hd⟩
  have he := hz.trans hu.score_ge
  rw [Ramp.cuts_score] at he
  have hh : -H ≤ ∑ i, ((score (u i):ℝ) - speed*t) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    linarith only [he]
  refine hh.trans (Finset.sum_le_sum fun i hi => sub_le_sub_right (Nat.cast_le.mpr ?_) _)
  apply (hb i).le_best.trans
  exact Finset.le_sup (mem_nearby.mpr ⟨hu.site_mem i,_,hc.mem,hg _ hw.mem _ hu.mem i hi⟩)

def barrier (P : Prices) (B : Box) (Z L R : ℝ) (i : ℤ) : Set (Sequence n) :=
  {r | P.maximum (joined r) < ((i:ℝ)+2)*L ∧ guard P B Z (i*L) R r}

theorem barrier_lower (P : Prices) (B : Box) (Z L R : ℝ) (i : ℤ) :
    Lower (barrier (n := n) P B Z L R i) :=
  fun _ _ h hs =>
    ⟨lt_of_le_of_lt (P.mono h.joined) hs.1, Thin.mono hs.2 (contenders_grow h)⟩

def avoids (P : Prices) (B : Box) (Z L R : ℝ) : Set (Sequence n) :=
  {r | let M := P.maximum (joined r)
       guard P B Z (M-2*L) R r ∧ miss P B Z (M-L) r}

theorem bin_cover (hl : 0 < L) (hz : (n:ℝ)*(speed*t) - H ≤ Z)
    (P : Prices) (B : Box) (R : ℝ) :
    avoids (n := n) P B Z L R ⊆ ⋃ i, barrier P B Z L R i ∩ disjoint (trace P B Z (i*L) R H t) := by
  intro r hr
  obtain ⟨hg,x,w,y,u,hw,hu,hd⟩ := hr
  let M := P.maximum (joined r)
  let i := ⌊M/L⌋ - 1
  have h₁ : i*L ≤ M-L := by
    have h := (le_div_iff₀ hl).mp (Int.floor_le (M/L))
    simp only [i,Int.cast_sub,Int.cast_one]
    linarith only [h]
  have h₂ : M < ((i:ℝ)+2)*L := by
    have h := (div_lt_iff₀ hl).mp (Int.lt_floor_add_one (M/L))
    simp only [i,Int.cast_sub,Int.cast_one]
    linarith only [h]
  have hg' : guard P B Z (i*L) R r := by
    refine Thin.mono hg ?_
    rintro z ⟨a,v,hv,rfl⟩
    exact (hv.lower (show M-2*L ≤ i*L by linarith only [h₂])).mem
  refine Set.mem_iUnion.mpr ⟨i,⟨h₂,hg'⟩,miss_disjoint ?_ hg' hz⟩
  exact ⟨x,w,y,u,hw.lower h₁,hu.lower h₁,hd⟩

/-- For arbitrary fixed face prices, disjoint near-maximizers with
a common diameter bound at each cut have exponentially small probability
in the number of panels, up to the exponential cost of the score deficit. -/
theorem avoidance {d q c : ℝ} (ht : 0 < t) (hf : Fresh d q c t) (hq : 0 < q)
    (hl : 0 < L) (hz : (n:ℝ)*(speed*t) - H ≤ Z)
    (hd : 3*R ≤ d * spatialWidth t) (P : Prices) (A B : Box) :
    (Ramp.law A t n).real (avoids P B Z L R) ≤ exp (q / beta t * H - n*c) * 2 := by
  let f := fun r : Sequence n => ⌊P.maximum (joined r)/L⌋
  let E := exp (q / beta t * H - n*c)
  have h : Ramp.law A t n (avoids P B Z L R) ≤ ENNReal.ofReal E * 2 := by
    apply (measure_mono (bin_cover hl hz P B R)).trans
    apply levels A ht _ _ f (barrier_lower P B Z L R) (fun _ => trace_upper _ _ _ _ _ _ _)
    intro i r hr hh
    obtain ⟨s,⟨_,x,w,hw,rfl⟩,_⟩ := hh
    constructor
    · refine ⟨Int.le_floor.mpr ((le_div_iff₀ hl).mpr hw.bound),Int.floor_lt.mpr ?_⟩
      rw [div_lt_iff₀ hl,Int.cast_add,Int.cast_ofNat]
      exact hr.1
    · have h' := tracking_probability A (B := B) (H := H) hf hq hr.2 hd
      rw [Finset.card_univ,Fintype.card_fin] at h'
      refine le_trans (measure_mono ?_) h'
      exact fun _ h => h.2
  have he := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,ENNReal.toReal_ofNat] at he
  exact he

end Cylinder

end Coordinates

end Response

end
end KPZ
