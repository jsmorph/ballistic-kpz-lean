module

public import KPZ.Road.Locations

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

def bridgeGain (Λ : ℕ) {n : ℕ} (z : Block n) (R : ℕ) (y : ℤ) :=
  sSup ((reward Λ z 0) '' {u | offset u = y ∧ Confined R 0 u})

def bridgeMean (Λ n R : ℕ) (y : ℤ) :=
  ∫ z, bridgeGain Λ z R y ∂law Λ n

variable {Λ n R : ℕ} {y : ℤ} {u : Word n}

theorem reward_le_bridge (Λ : ℕ) (z : Block n) (hu : offset u = y) (hc : Confined R 0 u) :
    reward Λ z 0 u ≤ bridgeGain Λ z R y :=
  le_csSup ((Set.toFinite _).image _).bddAbove ⟨u,⟨hu,hc⟩,rfl⟩

theorem bridge_lower (Λ : ℕ) (z : Block n) (hy : y.natAbs ≤ n) (hr : y.natAbs ≤ R) :
    -(Λ:ℝ)*y.natAbs ≤ bridgeGain Λ z R y := by
  obtain ⟨u,hu,hc,h⟩ := confined_to Λ z (x := 0) (by simp) hr (by simpa)
  rw [sub_zero] at h
  rw [zero_add] at hu
  exact h.trans (reward_le_bridge Λ z hu hc)

theorem bridge_attained (Λ : ℕ) (z : Block n) (hy : y.natAbs ≤ n) (hr : y.natAbs ≤ R) :
    ∃ u : Word n, (offset u = y ∧ Confined R 0 u) ∧ reward Λ z 0 u = bridgeGain Λ z R y := by
  obtain ⟨u,hu,hc,_⟩ := confined_to Λ z (x := 0) (by simp) hr (by simpa)
  rw [zero_add] at hu
  have he : {w : Word n | offset w = y ∧ Confined R 0 w}.Nonempty := ⟨u,hu,hc⟩
  exact (he.image (reward Λ z 0)).csSup_mem ((Set.toFinite _).image _)

theorem bridge_full (Λ : ℕ) (z : Block n) (h : n ≤ R) (y : ℤ) :
    bridgeGain Λ z R y = gain Λ z 0 y := by
  simp [bridgeGain,gain,confined_full h]

theorem bridgeMean_full (Λ : ℕ) (h : n ≤ R) (y : ℤ) : bridgeMean Λ n R y = Penalty.mean Λ n y :=
  by simp only [bridgeMean,Penalty.mean,bridge_full _ _ h]

@[fun_prop] theorem measurable_bridge (Λ n R : ℕ) (y : ℤ) :
    Measurable (fun z : Block n => bridgeGain Λ z R y) := by
  simp only [bridgeGain,Set.image_eq_range,sSup_range]
  exact Measurable.iSup fun _ => measurable_reward _ _ _

theorem integrable_bridge (Λ : ℕ) (hy : y.natAbs ≤ n) (hr : y.natAbs ≤ R) :
    Integrable (fun z => bridgeGain Λ z R y) (law Λ n) := by
  apply (integrable_const ((1+(Λ:ℝ))*n)).mono' (measurable_bridge _ _ _ _).aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  obtain ⟨u,_,hu⟩ := bridge_attained Λ z hy hr
  rw [Real.norm_eq_abs,abs_le,← hu]
  constructor <;> linarith [reward_bounds Λ z 0 u,Nat.cast_nonneg (α := ℝ) n,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) Λ) (Nat.cast_nonneg n)]

abbrev Record (n R : ℕ) := Fin n → KPZ.window 0 R → Bool

def record (R : ℕ) (z : Block n) : Record n R :=
  fun i x => z i x.val

def fill (b : Record n R) : Block n :=
  fun i x => if hx : x ∈ KPZ.window 0 R then b i ⟨x,hx⟩ else false

@[fun_prop] theorem measurable_record (n R : ℕ) : Measurable (record (n := n) R) :=
  Measurable.of_eval fun i => Measurable.of_eval fun x =>
    (measurable_pi_apply x.val).comp (measurable_pi_apply i)

theorem reward_record (Λ : ℕ) (z : Block n) (hc : Confined R 0 u) :
    reward Λ (fill (record R z)) 0 u = reward Λ z 0 u := by
  apply hc.reward_eq
  intro i x hx
  have h : x ∈ KPZ.window 0 R := mem_window.mpr (by simpa)
  simp [fill,record,h]

theorem bridge_record (Λ : ℕ) (z : Block n) (R : ℕ) (y : ℤ) :
    bridgeGain Λ (fill (record R z)) R y = bridgeGain Λ z R y := by
  unfold bridgeGain
  congr 1
  exact Set.EqOn.image_eq (fun u hu => reward_record Λ z hu.2)

def winner (Λ : ℕ) (hy : y.natAbs ≤ n) (hr : y.natAbs ≤ R) (b : Record n R) : Word n :=
  (bridge_attained Λ (fill b) hy hr).choose

theorem winner_spec (Λ : ℕ) (hy : y.natAbs ≤ n) (hr : y.natAbs ≤ R) (z : Block n) :
    let w := winner Λ hy hr (record R z)
    offset w = y ∧ Confined R 0 w ∧ reward Λ z 0 w = bridgeGain Λ z R y := by
  obtain ⟨⟨he,hc⟩,hp⟩ := (bridge_attained Λ (fill (record R z)) hy hr).choose_spec
  exact ⟨he,hc,(reward_record Λ z hc).symm.trans (hp.trans (bridge_record Λ z R y))⟩

end
end KPZ.Road
