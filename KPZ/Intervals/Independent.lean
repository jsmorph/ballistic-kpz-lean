module

public import KPZ.Intervals.Laws
public import KPZ.GridPart

@[expose] public section

namespace KPZ.Intervals

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open ProbabilityTheory

variable {s t : ℝ} {S : Finset ℝ} {ι : Type*} {q : ι → Interval}

theorem future_inter {A : Set Slice} {B : Set Timeline}
    (h : s < t) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hu : Uses S (· ∈ B)) (ht : ∀ a ∈ S, t ≤ a) :
    process ((fun ρ : Timeline => ρ (s,t)) ⁻¹' A ∩ B) =
      process ((fun ρ : Timeline => ρ (s,t)) ⁻¹' A) * process B := by
  let f := B.indicator (1 : Timeline → ℕ)
  have hf : Measurable f := measurable_one.indicator hB
  have hu' : Uses S f := by
    intro ρ η he
    by_cases hρ : ρ ∈ B
    · have hη : η ∈ B := (hu ρ η he).mp hρ
      simp [f,hρ,hη]
    · have hη : η ∉ B := mt (hu ρ η he).mpr hρ
      simp [f,hρ,hη]
  have hp := future_joint h hf hu' ht
  have : IsProbabilityMeasure (process.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have he : f ⁻¹' {1} = B := by
    ext ρ
    by_cases hρ : ρ ∈ B <;> simp [hρ,f]
  have hh := hp.measure_preimage (hA.prod (measurableSet_singleton 1)).nullMeasurableSet
  rw [Measure.prod_prod,Measure.map_apply hf (measurableSet_singleton _),he] at hh
  rw [(clock_law s t).measure_preimage hA.nullMeasurableSet]
  convert hh using 2
  rw [← he]
  rfl

def Separated (q : ι → Interval) : Prop :=
  Pairwise (fun i j => (q i).2 ≤ (q j).1 ∨ (q j).2 ≤ (q i).1)

theorem independent (hp : ∀ i, (q i).1 < (q i).2) (hd : Separated q) :
    iIndepFun (fun i (ρ : Timeline) => ρ (q i)) process := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro I A
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    intro hA
    rcases I.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨i,hi,hmin⟩ := I.exists_min_image (fun i => (q i).1) hne
    let T := I.erase i
    let S := endpoints (T.image q)
    let B := ⋂ j ∈ T, (fun ρ : Timeline => ρ (q j)) ⁻¹' A j
    have ht (j : ι) (hj : j ∈ T) : (q i).2 ≤ (q j).1 := by
      obtain ⟨hn,hj'⟩ := Finset.mem_erase.mp hj
      exact (hd hn.symm).resolve_right (not_le_of_gt ((hmin _ hj').trans_lt (hp j)))
    have hT : ∀ a ∈ S, (q i).2 ≤ a := by
      intro a ha
      rcases Finset.mem_union.mp ha with h|h
      · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
        exact ht _ hj
      · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
        exact (ht _ hj).trans (hp j).le
    have hB : MeasurableSet B := MeasurableSet.biInter T.countable_toSet fun j hj =>
      (hA _ (Finset.mem_of_mem_erase hj)).preimage (measurable_pi_apply _)
    have hu : Uses S (· ∈ B) := by
      intro ρ η he
      have eq (j : ι) (hj : j ∈ T) : ρ (q j) = η (q j) :=
        congrFun (uses_restrict (T.image q) ρ η he) ⟨q j, Finset.mem_image_of_mem q hj⟩
      simp only [B, Set.mem_iInter,Set.mem_preimage]
      exact propext ⟨fun h j hj => eq _ hj ▸ h j hj,fun h j hj => (eq _ hj).symm ▸ h j hj⟩
    have hi' := ih T (Finset.erase_ssubset hi) fun j hj => hA _ (Finset.mem_of_mem_erase hj)
    have hBi := future_inter (hp i) (hA _ hi) hB hu hT
    rw [← Finset.mul_prod_erase _ _ hi,← hi',← hBi]
    conv_lhs => rw [← Finset.insert_erase hi, Finset.set_biInter_insert]


theorem independent_law [Fintype ι] (hp : ∀ i, (q i).1 < (q i).2) (hd : Separated q) :
    MeasurePreserving (fun (ρ : Timeline) i => ρ (q i)) process
      (Measure.pi fun i => clocks (duration (q i).1 (q i).2)) := by
  refine ⟨by fun_prop,?_⟩
  rw [(independent hp hd).map_fun_eq_pi_map (fun i => (measurable_pi_apply _).aemeasurable)]
  exact congrArg Measure.pi (funext fun i => (clock_law _ _).map_eq)

theorem partition_law {n : ℕ} {v : Fin (n+1) → ℝ} (h : StrictMono v) :
    MeasurePreserving (fun (ρ : Timeline) (i : Fin n) => ρ (v i.castSucc,v i.succ)) process
      (Measure.pi fun i : Fin n => clocks (duration (v i.castSucc) (v i.succ))) := by
  apply independent_law (q := fun i : Fin n => (v i.castSucc,v i.succ))
  · exact fun i => h (Nat.lt_succ_self i.val)
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt|hgt
  · left; exact h.monotone hlt
  · right; exact h.monotone hgt

end
end KPZ.Intervals
