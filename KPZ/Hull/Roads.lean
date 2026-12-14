module

public import KPZ.Hull.Supports

@[expose] public section

namespace KPZ.Hull

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests

variable {F : Filter ℕ} {C : ℕ → Setup} {P J T R : ℕ} {h u v ν ε : ℝ}
  {c : Setup} {S : Set ℤ} {j : ℤ} {w : List Point}

theorem eventual_fee (P R : ℕ) (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, bufferError P T R ≤ ε*T := by
  filter_upwards [(buffer_growth P R).eventually (gt_mem_nhds he),
    eventually_gt_atTop 0] with T ht ht'
  exact (div_lt_iff₀ (by positivity : (0:ℝ) < T)).mp ht |>.le

theorem eventual_small (M : ℝ) (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, M ≤ ε*T := by
  filter_upwards [(fixed_over_m M).eventually (gt_mem_nhds he),
    eventually_gt_atTop 0] with T ht ht'
  exact (div_lt_iff₀ (by positivity : (0:ℝ) < T)).mp ht |>.le

theorem selected (ha : Allowed c P T R S) (hs : Spacing J P) (hr : 2 ≤ R)
    (ht : buffer P ≤ T) (hj : j ∈ S) (hw : Plan J 0 (finish T j) w) (h : ℝ)
    (he : bufferError P T R ≤ ε*T) {x : ℝ × ℝ}
    (hv : |(select ha h).meanJ-x.1*(T+buffer P:ℕ)| ≤ ε*(T+buffer P:ℕ))
    (hq : (select ha h).meanQ ≤ (x.2+ε)*(T+buffer P:ℕ)) :
    Realizes ((select ha h).includeBuffer hs ht) x ε (uniformBound J P T R h) := by
  have hε : 0 < ε := pos_of_mul_pos_left ((bufferError_pos _ _ _).trans_le he)
    (Nat.cast_nonneg _)
  exact ⟨(select_tail ha hs hr ((buffer_wide P).trans ht) hj hw h).1,hv,hq,
    (select ha h).extra_mean.trans (he.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right T _)) hε.le))⟩

theorem selected_j (ha : Allowed c P T R {j}) (h : ℝ) :
    (select ha h).meanJ = j := by
  have he (ω : Inputs) : (select ha h).j ω = j := select_mem ha h ω
  simp [Policy.meanJ,he]

theorem selected_q (ha : Allowed c P T R S) (hs : Spacing J P) (hr : 2 ≤ R)
    (ht : buffer P ≤ T) (hj : j ∈ S) (hw : Plan J 0 (finish T j) w) :
    (select ha 0).meanQ ≤ roadBudget P*(T+1:ℝ) := by
  have hi := charge_integrable c P hw
  have hl := charge_mean c P hw
  simp only [finish,Prod.fst_zero,sub_zero,Int.toNat_natCast] at hl
  apply le_trans _ hl
  apply integral_mono (select ha 0).integrable_q hi
  intro ω
  have hh := plan_lower c hs hr ((buffer_wide _).trans ht) hj hw 0 ω
  rw [← select_eq ha] at hh
  simp only [abs_zero,zero_mul,neg_zero,zero_sub,neg_le_neg_iff] at hh
  exact hh

theorem rounded_plan (hs : Spacing J P) (hv : 100002 ≤ (1-ν)*J) (ht : buffer P ≤ T)
    (hu : 0 ≤ u) (hν : u ≤ ν) :
    ∃ w, Plan J 0 (finish T ⌊u*T⌋) w := by
  have hJ := hs.large
  have ht' := (buffer_wide P).trans ht
  have ht₁ : (J:ℤ) ≤ (finish T ⌊u*T⌋).1-(0:Point).1 := by
    simp only [finish,Prod.fst_zero,sub_zero]
    have := hs.wide
    omega
  have hx : |((finish T ⌊u*T⌋).2:ℝ) - (0:Point).2| ≤
      ν*(((finish T ⌊u*T⌋).1:ℝ)-(0:Point).1) := by
    simp only [finish,Prod.fst_zero,Prod.snd_zero,Int.cast_natCast,Int.cast_zero,sub_zero]
    rw [abs_of_nonneg (show (0:ℝ) ≤ ↑⌊u*T⌋ by positivity)]
    exact (Int.floor_le _).trans (mul_le_mul_of_nonneg_right hν (by positivity))
  obtain ⟨_,_,w,_,_,_,hw,_⟩ := plan_interior (by omega) hv ht₁ hx
  exact ⟨w,hw⟩

theorem road_nonneg (F : Filter ℕ) (C : ℕ → Setup) (hs : Spacing J P)
    (hv : 100002 ≤ (1-ν)*J) (hu : 0 ≤ u) (hν : u ≤ ν) :
    (u,roadBudget P) ∈ attainable F C P := by
  intro ε he
  obtain ⟨T,ht,hb,he'⟩ := ((eventually_ge_atTop (buffer P)).and
    ((eventual_fee P 2 he).and (eventual_small (1+u*buffer P) he))).exists
  obtain ⟨w,hw⟩ := rounded_plan hs hv ht hu hν
  have ht' := buffer_pos P
  refine ⟨T+buffer P,reach P T 2,uniformBound J P T 2 0,by omega,
    (uniformBound_pos _ _ _ _ _).le,Eventually.of_forall fun n => ?_⟩
  have hj : ⌊u*T⌋ ∈ ({⌊u*T⌋} : Set ℤ) := Set.mem_singleton _
  have ha := plan_allowed (C n) hs le_rfl ((buffer_wide P).trans ht) hj hw
  refine ⟨_,selected ha hs le_rfl ht hj hw 0 hb ?_ ?_⟩
  · rw [selected_j,Nat.cast_add,abs_le]
    simp only
    constructor <;> linarith only [Int.floor_le (u*T),Int.lt_floor_add_one (u*T),he',
      mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) (buffer P)),
      mul_nonneg hu (Nat.cast_nonneg (α := ℝ) (buffer P))]
  apply (selected_q ha hs le_rfl ht hj hw).trans
  rw [Nat.cast_add]
  have h₁ : (1:ℝ) ≤ buffer P := by exact_mod_cast ht'
  exact mul_le_mul (le_add_of_nonneg_right he.le) (add_le_add_right h₁ _)
    (by positivity) ((roadBudget_pos P).le.trans (le_add_of_nonneg_right he.le))

theorem road (F : Filter ℕ) (C : ℕ → Setup) (hs : Spacing J P)
    (hv : 100002 ≤ (1-ν)*J) (hu : |u| ≤ ν) :
    (u,roadBudget P) ∈ attainable F C P := by
  rcases le_total 0 u with h|h
  · exact road_nonneg F C hs hv h ((le_abs_self _).trans hu)
  simpa only [neg_neg] using reflect
    (road_nonneg F C hs hv (neg_nonneg.mpr h) ((neg_le_abs _).trans hu))

end
end KPZ.Hull
