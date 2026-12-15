module

public import KPZ.Response.ClockBins
public import KPZ.Intervals.Composition

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

def left {n : ℕ} (i : Fin (2^n)) : Fin (2^(n+1)) :=
  ⟨2*i.val,by rw [pow_succ]; omega⟩

def right {n : ℕ} (i : Fin (2^n)) : Fin (2^(n+1)) :=
  ⟨2*i.val+1,by rw [pow_succ]; omega⟩

def merge (n : ℕ) (u : Row (n+1)) : Row n := fun j => u (left j) + u (right j)

theorem date_coarse (m : ℤ) (n j : ℕ) : date m (n+1) (2*j) = date m n j := by
  simp only [date,step,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem observe_merge (n : ℕ) (i : Tile) :
    ∀ᵐ ξ ∂process, observe ξ i n = merge n (observe ξ i (n+1)) := by
  have hh (j : Fin (2^n)) : ∀ᵐ ξ ∂process, observe ξ i n j = merge n (observe ξ i (n+1)) j := by
    have h₁ := (bins_positive (n+1) (i.1,left j)).le
    have h₂ := (bins_positive (n+1) (i.1,right j)).le
    filter_upwards [concat h₁ h₂] with ξ he
    change ξ (date i.1 (n+1) (2*j.val),date i.1 (n+1) (2*j.val+1+1)) =
      join (ξ (bin i.1 (n+1) (left j)),ξ (bin i.1 (n+1) (right j))) at he
    rw [date_coarse,show 2*j.val+1+1 = 2*(j.val+1) by omega,date_coarse] at he
    change ξ (bin i.1 n j) = _ at he
    rw [observe,he,join,List.length_append]
    rfl
  exact (ae_all_iff.mpr hh).mono fun _ h => funext h

def unitLaw : Measure Counts := process.map (fun ξ => observe ξ (0,0))

instance : IsProbabilityMeasure unitLaw := by
  unfold unitLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

def law : Measure Input := Measure.infinitePi (fun _ => unitLaw)

instance : IsProbabilityMeasure law := by unfold law; infer_instance

theorem unit_law (n : ℕ) :
    MeasurePreserving (fun y : Counts => y n) unitLaw (rowLaw n) := by
  refine ⟨measurable_pi_apply _,?_⟩
  rw [unitLaw,Measure.map_map (measurable_pi_apply _) (by fun_prop)]
  exact ((measurePreserving_eval_infinitePi (fun _ : Tile => rowLaw n) (0,0)).comp
    (level_law n)).map_eq

theorem input_level (n : ℕ) :
    MeasurePreserving (level n) law (Measure.infinitePi fun _ => rowLaw n) := by
  refine ⟨measurable_level _,?_⟩
  have he := Measure.infinitePi_map_pi (fun _ : Tile => unitLaw)
    (f := fun _ y => y n) (fun _ => measurable_pi_apply _)
  simp only [(unit_law n).map_eq] at he
  exact he

theorem input_merge (n : ℕ) (i : Tile) :
    ∀ᵐ y ∂law, y i n = merge n (y i (n+1)) := by
  have hu : ∀ᵐ y ∂unitLaw, y n = merge n (y (n+1)) := by
    unfold unitLaw
    refine (ae_map_iff (by fun_prop) ?_).mpr (observe_merge n _)
    exact measurableSet_eq_fun (measurable_pi_apply _) ((measurable_of_countable
      (merge n)).comp (measurable_pi_apply _))
  exact (measurePreserving_eval_infinitePi (fun _ : Tile => unitLaw) i).quasiMeasurePreserving.ae hu

private theorem coarse_row {m n : ℕ} (h : m ≤ n) :
    ∃ f : Row n → Row m, (∀ᵐ ξ ∂process, ∀ i, observe ξ i m = f (observe ξ i n)) ∧
      ∀ᵐ y ∂law, ∀ i, y i m = f (y i n) := by
  induction h with
  | refl => exact ⟨id,ae_of_all _ fun _ _ => rfl,ae_of_all _ fun _ _ => rfl⟩
  | @step n _ ih =>
    obtain ⟨f,hf,hg⟩ := ih
    refine ⟨f ∘ merge n,?_,?_⟩
    · filter_upwards [hf,ae_all_iff.mpr (observe_merge n)] with ξ h₁ h₂ i
      rw [h₁ i,h₂ i]
      rfl
    · filter_upwards [hg,ae_all_iff.mpr (input_merge n)] with y h₁ h₂ i
      rw [h₁ i,h₂ i]
      rfl

private abbrev Rows := (n : ℕ) → Tile → Row n

private def pack (y : Input) : Rows := fun n => level n y

private theorem pack_law (J : Finset ℕ) :
    (process.map (pack ∘ observe)).map J.restrict = (law.map pack).map J.restrict := by
  let n := J.sup id
  have hx (m : J) : m.val ≤ n := Finset.le_sup (f := id) m.property
  choose f hf hg using fun m : J => coarse_row (hx m)
  let g := fun (u : Tile → Row n) (m : J) (i : Tile) => f m (u i)
  have hm : Measurable g := Measurable.of_eval fun m => Measurable.of_eval fun i =>
    (measurable_of_countable (f m)).comp (measurable_pi_apply i)
  have hp : Measurable pack := Measurable.of_eval measurable_level
  have hr : Measurable (J.restrict : Rows → (m : J) → Tile → Row m.val) := J.measurable_restrict
  have he : (J.restrict ∘ (pack ∘ observe)) =ᵐ[process] g ∘ (level n ∘ observe) :=
    (ae_all_iff.mpr hf).mono fun _ h => funext fun m => funext (h m)
  have he' : J.restrict ∘ pack =ᵐ[law] g ∘ level n :=
    (ae_all_iff.mpr hg).mono fun _ h => funext fun m => funext (h m)
  rw [Measure.map_map hr (hp.comp measurable_observe),Measure.map_map hr hp,
    Measure.map_congr he,Measure.map_congr he',← Measure.map_map hm
    ((measurable_level n).comp measurable_observe),← Measure.map_map hm (measurable_level n),
    (level_law n).map_eq,(input_level n).map_eq]

theorem observe_law : MeasurePreserving observe process law := by
  refine ⟨measurable_observe,?_⟩
  have h : process.map (pack ∘ observe) = law.map pack :=
    IsProjectiveLimit.unique pack_law (fun _ => rfl)
  let unpack := fun (y : Rows) (i : Tile) (n : ℕ) => y n i
  have hm : Measurable unpack := by unfold unpack; fun_prop
  have hp : Measurable pack := Measurable.of_eval measurable_level
  have he := congrArg (fun μ => Measure.map unpack μ) h
  rw [Measure.map_map hm (hp.comp measurable_observe),Measure.map_map hm hp,
    show unpack ∘ pack = id by rfl,Measure.map_id] at he
  exact he

end Coordinates

end Response

end
end KPZ
