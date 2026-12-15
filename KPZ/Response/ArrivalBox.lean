module

public import KPZ.Response.SlopeBox
public import KPZ.Response.SiteTails

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Fields Calibration

def Experiment.Supported {κ : RightList} (e : Experiment κ) (R : ℕ) :=
  (∀ i ∈ e.A.indices, e.A.site i ∈ window 0 R) ∧
  (∀ j ∈ e.B.indices, e.B.site j ∈ window 0 R)

theorem Experiment.Admissible.supported {e : Experiment} {R : ℕ} {g : ℝ}
    (h : e.Admissible R g) : e.Supported R :=
  ⟨fun i hi => (h.2 i hi).1,by simpa [B,singletonRight] using h.1⟩

namespace Truncation

def sources (n : ℝ≥0) : Box := window 0 ⌊(n:ℝ)^2⌋₊

def distanceLimit (n : ℝ≥0) (z : ℤ) := max ((n:ℝ)^4) (z.natAbs:ℝ) / 2

def longStart (n : ℝ≥0) (z : ℤ) : Set Slice :=
  ⋃ i ∈ sources n, {ω | ∃ B w, Path (ω B) i w ∧ distanceLimit n z < (w.length:ℝ)}

variable {n s : ℝ≥0} {z y : ℤ} {ω : Slice}

theorem longStart_measurable (n : ℝ≥0) (z : ℤ) : MeasurableSet (longStart n z) := by
  refine Finset.measurableSet_biUnion _ fun i _ => ?_
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun B => ?_
  exact (Set.to_countable {r : History | ∃ w, Path r i w ∧
    distanceLimit n z < (w.length:ℝ)}).measurableSet.preimage
      (show Measurable (fun ω : Slice => ω B) from measurable_pi_apply B)

theorem start_bound (hn : 8 ≤ (n:ℝ)) (hs : (s:ℝ) ≤ (n:ℝ)^2) (z : ℤ) :
    (clocks s).real (longStart n z) ≤ 3*(n:ℝ)^2*exp (-scale n)*exp (-(z.natAbs:ℝ)/4) := by
  have hn₁ : 1 ≤ (n:ℝ) := by linarith
  have hc : ((sources n).card:ℝ) ≤ 3*(n:ℝ)^2 := by
    rw [sources,window_card]
    push_cast
    linarith only [Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^2),one_le_pow₀ hn₁ (n := 2)]
  have hl : scale n ≤ (n:ℝ)^2 :=
    pow_le_pow_left₀ (log_nonneg hn₁) (log_le_self n.coe_nonneg) _
  have hj : 40*(n:ℝ)^2 ≤ (n:ℝ)^4 := by
    have hm : 40 ≤ (n:ℝ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (n:ℝ))]
  have hd : 9*s-distanceLimit n z ≤ -scale n + -(z.natAbs:ℝ)/4 := by
    unfold distanceLimit
    linarith only [hj,hs,hl,le_max_left ((n:ℝ)^4) (z.natAbs:ℝ),
      le_max_right ((n:ℝ)^4) (z.natAbs:ℝ)]
  apply (measureReal_biUnion_finset_le _ _).trans
  refine (Finset.sum_le_sum (fun i _ => path_length_tail s i (distanceLimit n z))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_assoc _ (exp _),← exp_add]
  exact mul_le_mul hc (exp_le_exp.mpr hd) (exp_pos _).le (by positivity)

theorem arrive_short {J : Prizes} (hn : 8 ≤ (n:ℝ))
    (hs : ∀ i ∈ J.indices, J.site i ∈ sources n) (h : ω ∉ longStart n z)
    (hy : J.arrive y ω ≠ ⊥) :
    (y.natAbs:ℝ) < max ((n:ℝ)^4) (z.natAbs:ℝ) := by
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hy
  obtain ⟨i,hi,k,hk,_⟩ := Prizes.arrive_attained ha.symm
  obtain ⟨B,w,hp,he,_⟩ := score_has_path hk
  have hl : (w.length:ℝ) ≤ distanceLimit n z :=
    le_of_not_gt fun h' => h (Set.mem_biUnion (hs i hi) ⟨B,w,hp,h'⟩)
  have hx := hs i hi
  rw [sources,mem_window,sub_zero,Nat.le_floor_iff (by positivity)] at hx
  have hm := decision_bound (J.site i) w
  rw [he] at hm
  have hy' : (y.natAbs:ℝ) ≤ (J.site i).natAbs + (w.length:ℝ) := by
    exact_mod_cast (show y.natAbs ≤ (J.site i).natAbs + w.length by omega)
  have hh : 2*(n:ℝ)^2 < (n:ℝ)^4 := by
    have : 2 < (n:ℝ)^2 := by nlinarith
    linarith only [mul_lt_mul_of_pos_right this (by positivity : 0 < (n:ℝ)^2)]
  unfold distanceLimit at hl
  linarith only [hy',hx,hl,hh,le_max_left ((n:ℝ)^4) (z.natAbs:ℝ)]

variable {κ : RightList} {e : Experiment κ} {p : Slices} {D L : ℝ}

theorem absent (hn : 8 ≤ (n:ℝ)) (he : e.Supported ⌊(n:ℝ)^2⌋₊) (hz : z ∉ sites n)
    (h : p.1 ∉ longStart n z) : e.X z p = 0 ∧ e.Y z p = 0 := by
  have ha : e.A.arrive z p.1 = ⊥ := by
    by_contra hr
    have hh := arrive_short hn (J := e.A) he.1 h hr
    rw [max_eq_right (le_of_not_ge (mt mem_sites.mpr hz))] at hh
    exact hh.false
  have hx (b : ℝ) : ¬ e.Seam z b p.1 := fun hs => hs.left ha
  have hy (j : ℤ) : ¬ e.MergeAt j z p := fun hm => hm.1.1.reached ha
  simp [Experiment.X,Experiment.density,Experiment.xTerm,hx,
    Experiment.Y,Experiment.mergerTerm,hy]

theorem good_gradient (hn : 8 ≤ (n:ℝ)) (he : e.Supported ⌊(n:ℝ)^2⌋₊)
    (hz : z ∈ sites n) (hD : 0 ≤ D) (h : p.1 ∉ longStart n z) (hs : p.2 ∉ badSlope n D) :
    e.Gradient p D ∧ Experiment.P z p ≤ D+2 := by
  have hr (x : ℤ) (hx : e.A.arrive x p.1 ≠ ⊥ ∨ e.B.arrive x p.1 ≠ ⊥) : x ∈ sites n := by
    have hh : (x.natAbs:ℝ) < max ((n:ℝ)^4) (z.natAbs:ℝ) := by
      rcases hx with ha|hb
      · exact arrive_short hn (J := e.A) he.1 h ha
      · exact arrive_short hn (J := e.B) he.2 h hb
    rw [max_eq_left (mem_sites.mp hz)] at hh
    exact mem_sites.mpr hh.le
  refine ⟨⟨hD,fun x hx => (le_abs_self _).trans (slope_le hs (hr x hx) (by omega))⟩,?_⟩
  rw [Experiment.P,add_comm _ (2:ℝ)]
  apply add_le_add_right
  refine (Finset.sup'_le_iff _ _).mpr fun y hy => ?_
  rw [abs_sub_comm]
  apply slope_le hs hz
  rw [mem_window] at hy
  omega

theorem good_eq (hn : 8 ≤ (n:ℝ)) (he : e.Supported ⌊(n:ℝ)^2⌋₊) (hp : Marked p)
    (hz : z ∈ sites n) (hD : 0 ≤ D) (hL : 4+3*D ≤ L)
    (h : p.1 ∉ longStart n z) (hs : p.2 ∉ badSlope n D) :
    e.truncatedX L z p = e.X z p := by
  obtain ⟨hg,hh⟩ := good_gradient hn he hz hD h hs
  exact Experiment.truncatedX_eq hg hp (by linarith)

end Truncation

end Response

end
end KPZ
