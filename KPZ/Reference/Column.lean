module

public import KPZ.Reference.Output

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

def skip (j i : ℤ) := if i < j then i else i+1

theorem skip_inj (j : ℤ) : Function.Injective (skip j) := by
  intro i k he
  unfold skip at he
  split_ifs at he <;> omega

theorem separate_one {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (j : ℤ) :
    MeasurePreserving (fun x : ℤ → E => (x j,fun i => x (skip j i)))
      (iid μ) (μ.prod (iid μ)) := by
  have hj (i : ℤ) : skip j i ≠ j := by unfold skip; split <;> omega
  have hi := (iIndepFun_infinitePi (P := fun _ : ℤ => μ)
    (X := fun _ x => x) (fun _ => measurable_id)).indepFun_set {j} {i | i ≠ j}
      (by simp) (fun i => measurable_pi_apply i)
  have hs : IndepFun (fun x : ℤ → E => x j) (fun x i => x (skip j i)) (iid μ) :=
    hi.comp (measurable_pi_apply (⟨j,rfl⟩ : ({j} : Set ℤ)))
      (Measurable.of_eval fun i => measurable_pi_apply
        (⟨skip j i,hj i⟩ : {k : ℤ // k ≠ j}))
  refine ⟨by fun_prop,?_⟩
  have he := hs.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
    (Measurable.of_eval fun i => measurable_pi_apply _).aemeasurable
  unfold iid at he
  rw [Measure.infinitePi_map_eval,Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℤ => μ) (skip_inj j)] at he
  exact he

theorem right_first {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {μ : Measure A} {ν : Measure B} {ρ : Measure C}
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun x : A × B × C => (x.2.1,x.1,x.2.2))
      (μ.prod (ν.prod ρ)) (ν.prod (μ.prod ρ)) :=
  (measurePreserving_prodAssoc _ _ _).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).comp
      ((measurePreserving_prodAssoc _ _ _).symm MeasurableEquiv.prodAssoc))

def expose (j : ℤ) (w : Rows) : ℝ × Row :=
  let u := applyRows split w
  (u.2 j,fun i => u.1 i - u.2 (skip j (i-1)))

theorem expose_law (a : Rate) (j : ℤ) :
    MeasurePreserving (expose j) (law a) ((rightLaw a).prod (iid (stepLaw a))) := by
  have h := right_first.comp (((MeasurePreserving.id (iid (leftLaw a))).prod
    (separate_one (rightLaw a) j)).comp (row_map (split_law a)))
  have hd := measurePreserving_fst.comp ((row_map (combine_law a)).comp
    ((MeasurePreserving.id (iid (leftLaw a))).prod (move_law (rightLaw a) (-1))))
  exact ((MeasurePreserving.id _).prod hd).comp h

def column (j : ℤ) (w : State) : ℝ × State :=
  let p := expose j (w.1,w.2 0)
  (p.1,p.2,fun i => w.2 (skip 0 i))

theorem column_law (a : Rate) (j : ℤ) :
    MeasurePreserving (column j) (process a) ((rightLaw a).prod (process a)) := by
  have h := ((measurePreserving_prodAssoc _ _ _).symm MeasurableEquiv.prodAssoc).comp
    ((MeasurePreserving.id (iid (stepLaw a))).prod (separate_one (iid (expMeasure 1)) 0))
  exact (measurePreserving_prodAssoc _ _ _).comp
    (((expose_law a j).prod (MeasurePreserving.id field)).comp h)


open Response (walk)

theorem column_first (j : ℤ) (w : State) :
    (column j w).1 = forward (profile w.1 0) (w.2 0) j - walk j w.1 := by
  have he := right_gain (profile w.1 0) (w.2 0) j
  rw [gradient_profile,profile,add_zero] at he
  exact he

theorem column_next {i j : ℤ} (hi : i ≤ j) (w : State) :
    (column j w).2.1 i = gradient (up (profile w.1 0) (w.2 0)) i := by
  have h := step (profile w.1 0) (w.2 0)
  rw [gradient_profile] at h
  have he := congrFun h i
  simp only [gradient,up,sub_sub_sub_cancel_right]
  change _ = gradient (forward (profile w.1 0) (w.2 0)) i
  rw [← he]
  simp only [column,expose,skip,ite_eq_left (show i-1 < j by omega)]
  rfl

theorem column_step (m : ℕ) {j i : ℤ} (hi : i ≤ j) (w : State) :
    height (m+1) w i - height 1 w j =
      height m (column j w).2 i - walk j (column j w).2.1 := by
  induction m generalizing i with
  | zero =>
    let G := up (profile w.1 0) (w.2 0)
    have h : walk j (gradient G) - walk i (gradient G) =
        walk j (column j w).2.1 - walk i (column j w).2.1 := by
      rw [Response.walk_sub hi,Response.walk_sub hi]
      exact Finset.sum_congr rfl fun k hk =>
        (column_next ((Finset.mem_Ioc.mp hk).2) w).symm
    have ht := profile_gradient G
    have hj := congrFun ht j
    have hi := congrFun ht i
    simp only [profile] at hj hi
    change G i - G j = walk i (column j w).2.1+0 - walk j (column j w).2.1
    linarith only [hj,hi,h]
  | succ m ih =>
    have he : (column j w).2.2 m = w.2 ↑(m+1) := by
      simp [column,skip,not_lt_of_ge (Int.natCast_nonneg m)]
    simp only [height,ascend,up,forward,he] at ih ⊢
    grind

def vertical (m : ℕ) (j : ℤ) (w : State) := height m w j + 2*m - walk j w.1

@[fun_prop] theorem measurable_vertical (m : ℕ) (j : ℤ) : Measurable (vertical m j) := by
  unfold vertical height
  fun_prop

theorem vertical_succ (m : ℕ) (j : ℤ) (w : State) :
    vertical (m+1) j w = (column j w).1 + vertical m j (column j w).2 := by
  have h := column_step m (le_refl j) w
  have hv : height 1 w j = forward (profile w.1 0) (w.2 0) j - 2 := by
    simp [height,ascend,up]
  rw [column_first,vertical,vertical]
  push_cast
  linarith only [hv,h]

end
end KPZ.Reference
