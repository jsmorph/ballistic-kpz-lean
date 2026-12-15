module

public import KPZ.Superlinear.Deficit
public import KPZ.RoadLower.Confined

@[expose] public section

namespace KPZ.Superlinear

open MeasureTheory Filter Topology Real
open Fields Calibration Fields.Contact PressureBlocks PressureBlocks.Dyad
open scoped NNReal ENNReal
noncomputable section

variable {α p q x y ε K : ℝ} {i j : ℕ}

open ProbabilityTheory

variable {k R : ℕ} {t : ℝ≥0} {a : ℝ} {X : Fin k → ℤ}

def miss (t : ℝ≥0) (a : ℝ) (X : Fin k → ℤ) : Set Slice :=
  ⋂ j, (offer t (X j) (X j) (-(3/4*a)))ᶜ

theorem measurable_miss (t : ℝ≥0) (a : ℝ) (X : Fin k → ℤ) : MeasurableSet (miss t a X) :=
  MeasurableSet.iInter fun _ => (offer_measurable _ _ _ _).compl

def copies (R : ℕ) (x : ℤ) := boxes (Equiv.addRight x) (window 0 R)

theorem copy_success (ha : 0 < a) {ω : Slice} {x : ℤ}
    (h : KPZ.Short.reaches 0 0 (speed*t+a)
      ((ω (copies R x)).map (Equiv.addRight x).symm)) :
    ω ∈ offer t x x (-(3/4*a)) := by
  obtain ⟨j,hj,hk⟩ := h
  refine ⟨copies R x,j,?_,by linarith only [ha,hk]⟩
  simpa using hj.shift x

theorem miss_bound (ha : 0 < a)
    (hp : p ≤ (historyLaw (window 0 R) t).real
      {r | KPZ.Short.reaches 0 0 (speed*t+a) r})
    (hd : Pairwise (fun i j => Disjoint (copies R (X i)) (copies R (X j)))) :
    (clocks t).real (miss t a X) ≤ (1-p)^k := by
  let D := fun j => copies R (X j)
  let S := {r | KPZ.Short.reaches 0 0 (speed*t+a) r}
  let B := fun j : Fin k => List.map (Equiv.addRight (X j)).symm ⁻¹' Sᶜ
  let F := fun j (ω : Slice) => ω (D j)
  have he := iIndepFun_iff_measure_inter_preimage_eq_mul.mp (clocks_iIndep D hd t) Finset.univ
    (sets := B) (fun _ _ => MeasurableSet.of_discrete)
  have hh (j : Fin k) : (clocks t).real (F j ⁻¹' B j) ≤ 1-p := by
    have hm := (relabel_historyLaw (Equiv.addRight (X j)) (window 0 R) t).comp
      (clocks_in t (D j))
    exact (hm.measureReal_preimage (s := Sᶜ) MeasurableSet.of_discrete.nullMeasurableSet).trans_le
      (by rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]; exact sub_le_sub_left hp _)
  apply le_trans (b := (clocks t).real (⋂ j ∈ Finset.univ, F j ⁻¹' B j))
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    exact Set.mem_iInter₂.mpr fun j _ h =>
      Set.mem_iInter.mp hω j (copy_success ha (R := R) h)
  rw [measureReal_def,he,ENNReal.toReal_prod,show (1-p)^k = ∏ _ : Fin k, (1-p) by simp]
  exact Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) (fun j _ => hh j)

def multiple (D : ℤ) (j : Fin k) : ℤ := ((j:ℤ)+1)*D

theorem multiple_pos {D : ℤ} (hD : 0 < D) (j : Fin k) : 0 < multiple D j := by
  unfold multiple
  positivity

theorem disjoint {D w : ℤ} (hR : 2*(R:ℤ) < D*w) :
    Pairwise (fun i j : Fin k => Disjoint (copies R (multiple D i*w)) (copies R (multiple D j*w))) := by
  have he (x y : ℤ) (h : x ∈ copies R y) : -R ≤ x-y ∧ x-y ≤ R := by
    obtain ⟨u,hu,hu'⟩ := Finset.mem_map.mp h
    change u+y=x at hu'
    rw [mem_window] at hu
    omega
  intro i j hij
  rw [Finset.disjoint_left]
  intro x hx hy
  have hi := he _ _ hx
  have hj := he _ _ hy
  have ht : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have hh (i : Fin k) : multiple D i*w = (i:ℤ)*(D*w) + D*w := by unfold multiple; ring
  rw [hh] at hi hj
  rcases lt_or_gt_of_ne ht with h|h
  · have ha := mul_le_mul_of_nonneg_right (show (i:ℤ)+1 ≤ j by omega) (show 0 ≤ D*w by omega)
    rw [add_mul,one_mul] at ha
    omega
  have ha := mul_le_mul_of_nonneg_right (show (j:ℤ)+1 ≤ i by omega) (show 0 ≤ D*w by omega)
  rw [add_mul,one_mul] at ha
  omega

end
end KPZ.Superlinear
