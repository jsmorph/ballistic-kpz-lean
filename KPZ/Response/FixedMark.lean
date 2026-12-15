module

public import KPZ.Response.NearMotion
public import KPZ.Response.ArrivalBox

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Fields Calibration Marks

namespace Motion

open ProbabilityTheory

def mark (t N : ℝ≥0) (ξ : Timeline) : Slices := (ξ (0,t),ξ (t,N))

variable {t N : ℝ≥0} {r R H D : ℝ} {x y : ℤ} {ξ : Timeline}

theorem mark_law (ht : 0 < t) (hN : t < N) :
    MeasurePreserving (mark t N) process (cutsLaw N t) := by
  let q : Bool → Interval := fun i => if i then (t,N) else (0,t)
  have hq : ∀ i, (q i).1 < (q i).2 := by
    intro i
    cases i <;> simp [q,ht,hN]
  have hs : Intervals.Separated q := by
    intro i j hij
    cases i <;> cases j <;> simp_all [q]
  have hi : IndepFun (fun ξ : Timeline => ξ (0,t)) (fun ξ => ξ (t,N)) process :=
    (Intervals.independent hq hs).indepFun (show false ≠ true by decide)
  refine ⟨(measurable_pi_apply _).prodMk (measurable_pi_apply _),?_⟩
  change process.map (fun ξ => (ξ (0,t),ξ (t,N))) = _
  rw [hi.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
    (measurable_pi_apply _).aemeasurable,(clock_law _ _).map_eq,(clock_law _ _).map_eq]
  simp [cutsLaw,duration]

def Displacement (x : ℤ) (r D : ℝ) (p : Slices) : Prop :=
  ∀ y : ℤ, ∀ k : ℕ, passageScore x y p.1 = ↑k →
    (seed x (join p):ℝ) ≤ k + (seed y p.2:ℝ) + r → |(y:ℝ)-x| ≤ D

theorem displacement_measurable (x : ℤ) (r D : ℝ) :
    MeasurableSet {p | Displacement x r D p} := by
  simp only [Displacement,imp_iff_or_not,Set.ofPred_forall,Set.ofPred_or]
  refine MeasurableSet.iInter fun y => MeasurableSet.iInter fun k =>
    MeasurableSet.union (MeasurableSet.union (MeasurableSet.const _) ?_)
      (((passageScore_measurable _ _ _).preimage measurable_fst).compl)
  simp only [not_le]
  exact measurableSet_lt (by fun_prop) (by fun_prop)

theorem NearCut.shift (ht : 0 < t) (h : NearCut t N r R (spaceMap (Equiv.addRight x) ξ))
    (hj : ξ (0,N) = join (mark t N ξ)) (hR : R*(maxSpeed*spatialWidth t) ≤ D) :
    Displacement x r D (mark t N ξ) := by
  intro y k hk he
  have hm := h (y-x) k
  simp only [spaceMap,score_shift,seed_shift,zero_add,sub_add_cancel,hj] at hm
  have h₁ := hm hk he
  rw [← Int.cast_sub,← radius_mul ht]
  exact (mul_le_mul_of_nonneg_right h₁ (mul_pos maxSpeed_pos (spatialWidth_pos ht)).le).trans hR

theorem displacement_bound (ht : 0 < t) (hN : t < N)
    (hR : R*(maxSpeed*spatialWidth t) ≤ D) (x : ℤ) :
    (cutsLaw N t).real {p | ¬Displacement x r D p} ≤ process.real {ξ | ¬NearCut t N r R ξ} := by
  rw [← (mark_law ht hN).measureReal_preimage (s := {p | ¬Displacement x r D p})
      (displacement_measurable x r D).compl.nullMeasurableSet,
    ← (spaceMap_law (Equiv.addRight x)).measureReal_preimage
      (s := {ξ | ¬NearCut t N r R ξ}) (nearCut_measurable t N r R).compl.nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
  filter_upwards [concat t.coe_nonneg (NNReal.coe_le_coe.mpr hN.le)] with ξ hj h
  exact fun hn => h (hn.shift ht hj hR)

theorem short_displacement (h : 9*t + H ≤ D) (x : ℤ) :
    (cutsLaw N t).real {p | ¬Displacement x r D p} ≤ exp (-H) := by
  let E := {ω : Slice | ∃ B w, Path (ω B) x w ∧ D < (w.length:ℝ)}
  have hm : MeasurableSet E := by
    unfold E
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun B =>
      (Set.to_countable {q : History | ∃ w, Path q x w ∧ D < (w.length:ℝ)}).measurableSet.preimage
        (show Measurable (fun ω : Slice => ω B) from measurable_pi_apply B)
  have hl : MeasurePreserving Prod.fst (cutsLaw N t) (clocks t) := by
    rw [cutsLaw,Real.toNNReal_coe]
    exact measurePreserving_fst
  apply le_trans _ ((hl.measureReal_preimage hm.nullMeasurableSet).trans_le
    ((path_length_tail t x D).trans (exp_le_exp.mpr (by linarith))))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro p hp
  by_contra hn
  apply hp
  intro y k hk _
  obtain ⟨B,w,hw,he,_⟩ := score_has_path hk
  have hh := decision_bound x w
  rw [he] at hh
  have hh' : |(y:ℝ)-x| ≤ (w.length:ℝ) := by
    rw [← Int.cast_sub]
    exact_mod_cast (show |y-x| ≤ (w.length:ℤ) by rw [abs_le]; omega)
  exact hh'.trans (not_lt.mp fun h' => hn ⟨B,w,hw,h'⟩)

theorem weaken {r' : ℝ} (hr : r' ≤ r) (x : ℤ) :
    (cutsLaw N t).real {p | ¬Displacement x r' D p} ≤
      (cutsLaw N t).real {p | ¬Displacement x r D p} := by
  apply measureReal_mono _ (measure_ne_top _ _)
  exact fun p h h' => h fun y k hk hy => h' y k hk (hy.trans (add_le_add le_rfl hr))

theorem prized_displacement {J : Prizes} {p : Slices}
    (h : ∀ i ∈ J.indices, Displacement (J.site i) r D p)
    (hy : J.arrive y p.1 ≠ ⊥) (hr : J.free (join p) - J.prefixScore y p - flatLevel y p.2 ≤ r) :
    ∃ i ∈ J.indices, |(y:ℝ)-J.site i| ≤ D := by
  obtain ⟨i,hi,k,hk,he⟩ := Prizes.arrive_attained (Prizes.arrive_coe (p := p) hy)
  refine ⟨i,hi,h i hi _ _ hk ?_⟩
  have hh := Prizes.le_free hi (join p)
  unfold flatLevel at hh hr
  linarith only [he,hh,hr]

theorem separated {e : Experiment} {p : Slices} {S : ℕ} {g : ℝ} {z : ℤ}
    (he : e.Admissible S g) (hg : 2*D+1 < g)
    (h : ∀ i ∈ window 0 S, Displacement i r D p) : ¬ e.Near z p r := by
  rintro ⟨⟨_,hs⟩,ha,hb⟩
  obtain ⟨i,hi,hx⟩ := prized_displacement (J := e.A)
    (fun i hi => h _ (he.2 i hi).1) hs.left ha
  have hB : ∀ i ∈ e.B.indices, Displacement (e.B.site i) r D p := by
    intro i hi
    have hi' : i = e.right := Finset.mem_singleton.mp hi
    exact hi'.symm ▸ h _ he.1
  obtain ⟨j,hj,hy⟩ := prized_displacement hB hs.right hb
  change |(z:ℝ)-e.site i| ≤ D at hx
  have hj' : j = e.right := Finset.mem_singleton.mp hj
  change |((z+1:ℤ):ℝ)-j| ≤ D at hy
  rw [hj',Int.cast_add,Int.cast_one] at hy
  linarith only [hg,(he.2 i hi).2,(abs_le.mp hx).2,(abs_le.mp hy).1]

end Motion

end Response

end
end KPZ
