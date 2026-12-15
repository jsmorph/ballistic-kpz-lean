module

public import KPZ.RoadLower.Success
public import KPZ.RoadLower.Exchange

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open Penalty Road Barrier ProbabilityTheory
open scoped Witness Classical

variable {D : Box} {Λ m r k : ℕ} {h : ℤ} {X : ℤ → ℤ} {Z : Environment}
  {ρ W E a b : ℝ} {ω : Inputs} {f : Route}

theorem Moderate.mono (hm : Moderate Λ b a Z X h m) (hb : b ≤ W) (ha : a ≤ E) :
    Moderate Λ W E Z X h m :=
  ⟨fun i hi => (hm.1 i hi).trans hb,fun i j hi hj => (neg_le_neg ha).trans (hm.2 i j hi hj)⟩

theorem moderate_measurable (f : Route) (Λ m : ℕ) (W E : ℝ) (h : ℤ) :
    MeasurableSet {ω : Inputs | Moderate Λ W E ω.1 (f.site ω) h m} := by
  unfold Moderate
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le ?_ measurable_const
    have hf (t : ℤ) : Measurable (fun ω => (f.site ω t:ℝ)) :=
      (Measurable.of_discrete (f := fun z : ℤ => (z:ℝ))).comp (f.measurable t)
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using ((hf (h+i)).sub (hf h)).norm
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (f.charge_regular Λ (h+i) (j-i)).1

def reward (Λ m r : ℕ) (W E : ℝ) (h : ℤ) (f : Route) (ω : Inputs) : Option D → ℝ
  | none => 0
  | some z => if Moderate Λ (W/4) (E/2) ω.1 (f.site ω) h m ∧
      z.val ∈ KPZ.window (f.site ω h) r then 1 else 0

theorem reward_measurable (f : Route) (Λ m r : ℕ) (W E : ℝ) (h : ℤ) (v : Option D) :
    Measurable (fun ω => reward Λ m r W E h f ω v) := by
  cases v with
  | none => exact measurable_const
  | some z =>
    have hm : MeasurableSet {ω | z.val ∈ KPZ.window (f.site ω h) r} :=
      (show MeasurableSet {x | z.val ∈ KPZ.window x r} from MeasurableSet.of_discrete).preimage
        (f.measurable _)
    exact Measurable.ite ((moderate_measurable f Λ m (W/4) (E/2) h).inter hm)
      measurable_const measurable_const

theorem reward_bit (Λ m r : ℕ) (W E : ℝ) (h : ℤ) (f : Route) (ω : Inputs) (v : Option D) :
    reward Λ m r W E h f ω v = 0 ∨ reward Λ m r W E h f ω v = 1 := by
  cases v with
  | none => exact Or.inl rfl
  | some z => rw [reward]; split <;> simp

theorem reward_mean (hρ : 0 ≤ ρ)
    (hm : Moderate Λ (W/4) (E/2) ω.1 (f.site ω) h m)
    (hs : KPZ.window (f.site ω h) r ⊆ D) :
    (2*r+1 : ℝ)*(ρ/D.card) ≤
      ∑ v : Option D, flag D ρ v * reward Λ m r W E h f ω v := by
  rw [Fintype.sum_option]
  simp only [flag,reward,hm,true_and,mul_zero,zero_add,mul_ite,mul_one]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg hρ (Nat.cast_nonneg _))
  have hc : (KPZ.window (f.site ω h) r).card ≤
      (Finset.univ.filter (fun z : D => z.val ∈ KPZ.window (f.site ω h) r)).card := by
    let g (z : KPZ.window (f.site ω h) r) : D := ⟨z.val,hs z.property⟩
    rw [← Fintype.card_coe,← Finset.card_univ]
    exact Finset.card_le_card_of_injOn g
      (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.property⟩)
      (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : D → ℤ) h))
  rw [window_card] at hc
  exact_mod_cast hc

def count (Λ m r : ℕ) (W E : ℝ) (h : ℤ) (f : Route) (v : Fin k → Option D) (ω : Inputs) :=
  ∑ i, reward Λ m r W E (time h m i.val) f ω (v i)

theorem count_measurable (Λ m r : ℕ) (W E : ℝ) (h : ℤ) (f : Route) (v : Fin k → Option D) :
    Measurable (count Λ m r W E h f v) :=
  Finset.measurable_sum _ fun _ _ => reward_measurable _ _ _ _ _ _ _ _

theorem count_chance (hd : 0 < D.card) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (ha : 8*a*D.card ≤ ρ^2*k*(2*r+1))
    (hm : Many m k h (fun j => Moderate Λ (W/4) (E/2) ω.1 (f.site ω) j m))
    (hs : ∀ i < k, KPZ.window (f.site ω (time h m i)) r ⊆ D) :
    1-exp (-a) ≤ ∑ v : Fin k → Option D, trial (flag D ρ) v *
      if a ≤ ρ*count Λ m r W E h f v ω then 1 else 0 := by
  let H (i : ℕ) := ∑ v : Option D, flag D ρ v * reward Λ m r W E (time h m i) f ω v
  apply success (flag_nonneg D hρ hρ') (flag_sum hd ρ) hρ hρ'
    (f := fun i : Fin k => reward Λ m r W E (time h m i.val) f ω)
    (fun i v => reward_bit _ _ _ _ _ _ _ _ _)
  change 4*a ≤ ρ * ∑ i : Fin k, H i.val
  obtain ⟨S,hS,hk,hm⟩ := hm
  rw [Fin.sum_univ_eq_sum_range]
  have h₁ : (S.card:ℝ)*((2*r+1)*(ρ/D.card)) ≤ ∑ i ∈ S, H i := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => reward_mean hρ (hm i hi) (hs _ (Finset.mem_range.mp (hS hi)))
  have h₂ : ∑ i ∈ S, H i ≤ ∑ i ∈ Finset.range k, H i := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hS ?_
    intro i _ _
    exact Finset.sum_nonneg fun v _ => mul_nonneg (flag_nonneg _ hρ hρ' _)
      (by rcases reward_bit Λ m r W E (time h m i) f ω v with h|h <;> simp [h])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h₁.trans h₂) hρ)
  have hk' : (k:ℝ) ≤ 2*S.card := by exact_mod_cast hk
  field_simp
  linarith only [ha,mul_le_mul_of_nonneg_left hk'
    (by positivity : (0:ℝ) ≤ ρ^2*(2*r+1))]

end
end KPZ.RoadLower
