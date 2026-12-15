module

public import KPZ.Response.RareMass
public import KPZ.Response.ExteriorTests

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

variable {X ι : Type} {u v : Pair} {S T : Set Tile}

/-- Dependence on the two arrays inside S at fixed centers. -/
def Local (S : Set Tile) (f : Pair → X) :=
  ∀ ⦃u v : Pair⦄, Set.EqOn u.1 v.1 S → Set.EqOn u.2 v.2 S → f u = f v

theorem Local.const (k : X) (S : Set Tile) : Local S (fun _ => k) := fun _ _ _ _ => rfl

theorem Local.refill_eq {f : Pair → X} (hf : Local S f) (u v : Pair) :
    f (refill S u v) = f v := hf (fill_eqOn S u.1 v.1) (fill_eqOn S u.2 v.2)

theorem Local.refill_disjoint {f : Pair → X} (hf : Local S f) (h : Disjoint S T) (u v : Pair) :
    f (refill T u v) = f u := by
  have hs : S ⊆ Tᶜ := Set.disjoint_left.mp h
  exact hf ((fill_eqOn_compl T u.1 v.1).mono hs) ((fill_eqOn_compl T u.2 v.2).mono hs)

theorem Local.section {A : Set Points} (ha : Outside Sᶜ A) (c : Center × Center) :
    Local S (fun y => y ∈ sectionAt A c) := by
  intro u v hu hv
  apply propext
  exact ha (p := packPair (c,u)) (q := packPair (c,v))
    ⟨rfl,rfl,by rw [compl_compl]; exact hu,by rw [compl_compl]; exact hv⟩

theorem sectionAt_measurable {A : Set Points} (ha : MeasurableSet A) (c : Center × Center) :
    MeasurableSet (sectionAt A c) :=
  ha.preimage ((packPair_law 1).measurable.comp (measurable_const.prodMk measurable_id))

theorem Local.independent [MeasurableSpace X] {s : ι → Set Tile} {f : ι → Pair → X}
    (hs : Pairwise fun i j => Disjoint (s i) (s j)) (hf : ∀ i, Local (s i) (f i))
    (hm : ∀ i, Measurable (f i)) : iIndepFun f freshLaw := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro I E hE
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    let A := ⋂ j ∈ I, f j ⁻¹' E j
    let B := f i ⁻¹' E i
    have hA : MeasurableSet A := MeasurableSet.biInter I.countable_toSet
      fun j hj => (hE j (Finset.mem_insert_of_mem hj)).preimage (hm j)
    have hB : MeasurableSet B :=
      (hE i (Finset.mem_insert_self i I)).preimage (hm i)
    have hp : Function.uncurry (refill (s i)) ⁻¹' (B ∩ A) = A ×ˢ B := by
      ext w
      have hh : refill (s i) w.1 w.2 ∈ A ↔ w.1 ∈ A := by
        simp only [A,Set.mem_iInter,Set.mem_preimage]
        exact forall_congr' fun j => forall_congr' fun hj => by
          rw [(hf j).refill_disjoint (hs (show j ≠ i from fun he => hi (he ▸ hj)))]
      change (f i (refill (s i) w.1 w.2) ∈ E i ∧ refill (s i) w.1 w.2 ∈ A) ↔
        (w.1 ∈ A ∧ f i w.2 ∈ E i)
      rw [(hf i).refill_eq,hh,and_comm]
    rw [Finset.set_biInter_insert,Finset.prod_insert hi,← ih (fun j hj =>
      hE j (Finset.mem_insert_of_mem hj))]
    change freshLaw (B ∩ A) = freshLaw B * freshLaw A
    rw [← (refill_law (s i)).measure_preimage (hB.inter hA).nullMeasurableSet,
      hp,Measure.prod_prod,mul_comm]

theorem local_sum_tail [Fintype ι] {s : ι → Set Tile} {f : ι → Pair → ℝ}
    {B : ℝ} (hs : Pairwise fun i j => Disjoint (s i) (s j))
    (hf : ∀ i, Local (s i) (f i)) (hm : ∀ i, Measurable (f i)) (hb : ∀ i y, f i y ≤ B)
    (he : ∀ i, ∫ y, exp (f i y) ∂freshLaw ≤ exp 1) (r : ℝ) :
    freshLaw.real {y | r ≤ ∑ i, f i y} ≤ exp ((Fintype.card ι:ℝ)-r) := by
  let g := fun i y => exp (f i y)
  let F := fun y => ∏ i, g i y
  have gm (i) : Measurable (g i) := (hm i).exp
  have gn (i y) : 0 ≤ g i y := (exp_pos _).le
  have gi : iIndepFun g freshLaw := Local.independent hs
    (fun i _ _ h₁ h₂ => congrArg exp (hf i h₁ h₂)) gm
  have fm : Measurable F := Finset.measurable_prod _ (fun i _ => gm i)
  have fn (y) : 0 ≤ F y := Finset.prod_nonneg fun i _ => gn i y
  have hF : Integrable F freshLaw := by
    refine Integrable.of_bound fm.aestronglyMeasurable (∏ _ : ι, exp B) (ae_of_all _ fun y => ?_)
    rw [norm_of_nonneg (fn y)]
    exact Finset.prod_le_prod₀ (fun i _ => gn i y) (fun i _ => exp_le_exp.mpr (hb i y))
  rw [exp_sub,le_div_iff₀ (exp_pos _),mul_comm]
  calc
    _ ≤ exp r * freshLaw.real {y | exp r ≤ F y} := by
      refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_pos _).le
      intro y hy
      simpa only [Set.mem_ofPred_eq,F,g,← exp_sum,exp_le_exp] using hy
    _ ≤ ∫ y, F y ∂freshLaw :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fn) hF _
    _ = ∏ i, ∫ y, g i y ∂freshLaw :=
      gi.integral_fun_prod_eq_prod_integral (fun i => (gm i).aestronglyMeasurable)
    _ ≤ ∏ _ : ι, exp 1 :=
      Finset.prod_le_prod₀ (fun i _ => integral_nonneg (gn i)) (fun i _ => he i)
    _ = exp (Fintype.card ι) := by rw [← exp_sum]; simp

end Coordinates

end Response

end
end KPZ
