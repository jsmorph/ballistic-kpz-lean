module

public import KPZ.Realize.Variance

@[expose] public section

namespace KPZ.Realize

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull

variable {c : Setup} {P t r m i k D : ℕ} {δ p A : ℝ}

theorem step (a : Strategy c P t r) (i : ℕ) (ω : Inputs) :
    |deviation a (i+1) ω-deviation a i ω| ≤ 2*r := by
  rw [deviation,deviation,Strategy.runs_successor,Int.cast_add,Nat.cast_add,Nat.cast_one]
  have hb : |((adapt c (t*i) (a.runs i).j a.j ω:ℤ):ℝ)| ≤ r := a.bounded_j _
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hb).1,(abs_le.mp hb).2,
    (abs_le.mp a.meanJ_bound).1,(abs_le.mp a.meanJ_bound).2]

theorem slope (a : Strategy c P t r) (hki : k ≤ i) (ω : Inputs) :
    |deviation a i ω-deviation a k ω| ≤ 2*r*((i-k:ℕ):ℝ) := by
  induction i, hki using Nat.le_induction with
  | base => simp
  | succ i h ih =>
    rw [Nat.succ_sub h,Nat.cast_succ,mul_add,mul_one,add_comm _ (2*(r:ℝ))]
    exact (abs_sub_le (deviation a (i+1) ω) (deviation a i ω) (deviation a k ω)).trans
      (add_le_add (step a i ω) ih)

def checkpoint (m D l : ℕ) := min ((m/D+1)*l) m

theorem near_checkpoint (hD : 0 < D) (hi : i ≤ m) :
    ∃ l < D, checkpoint m D l ≤ i ∧ (i-checkpoint m D l)*D ≤ m := by
  let b := m/D+1
  have hb : 0 < b := Nat.succ_pos _
  have hl := Nat.mul_div_le i b
  refine ⟨i/b,(Nat.div_lt_iff_lt_mul hb).mpr (hi.trans_lt (Nat.lt_mul_div_succ m hD)),?_⟩
  change min (b*(i/b)) m ≤ i ∧ (i-min (b*(i/b)) m)*D ≤ m
  rw [min_eq_left (hl.trans hi)]
  refine ⟨hl,(Nat.le_div_iff_mul_le hD).mp ?_⟩
  apply Nat.le_of_lt_succ
  change i-b*(i/b) < b
  have h := Nat.mod_add_div i b
  have h' := Nat.mod_lt i hb
  omega

theorem deviation_near (a : Strategy c P t r) (hr : 4*r ≤ δ*D)
    (hd : 0 < δ) (hki : k ≤ i) (h : (i-k)*D ≤ m) (ω : Inputs) :
    |deviation a i ω-deviation a k ω| ≤ δ*m/2 := by
  apply (slope a hki ω).trans
  have hh : ((i-k:ℕ):ℝ)*D ≤ m := by exact_mod_cast h
  have hu := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) (i-k))
  linarith only [hu,mul_le_mul_of_nonneg_left hh hd.le]

theorem tracking_bound (a : Strategy c P t r) (hD : 0 < D) (hr : 4*r ≤ δ*D)
    (hd : 0 < δ) (hm : 0 < m) :
    (inputs c.Λ).real {ω | ¬∀ i ≤ m, |deviation a i ω| ≤ δ*m} ≤
      D*(m*(r:ℝ)^2/(δ*m/2)^2) := by
  let E (l : ℕ) := {ω | δ*m/2 ≤ |deviation a (checkpoint m D l) ω|}
  have hsub : {ω | ¬∀ i ≤ m, |deviation a i ω| ≤ δ*m} ⊆ ⋃ l ∈ Finset.range D, E l := by
    intro ω hω
    simp only [Set.mem_ofPred_eq,not_forall,not_le] at hω
    obtain ⟨i,hi,h⟩ := hω
    obtain ⟨l,hl,hk,hm⟩ := near_checkpoint hD hi
    refine Set.mem_iUnion₂.mpr ⟨l,Finset.mem_range.mpr hl,?_⟩
    have hx := deviation_near a hr hd hk hm ω
    have hy := abs_sub_abs_le_abs_sub (deviation a i ω) (deviation a (checkpoint m D l) ω)
    change δ*m/2 ≤ _
    linarith only [h,hx,hy]
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ E).trans
  conv_rhs => rw [← nsmul_eq_mul,← Finset.card_range D]
  apply Finset.sum_le_card_nsmul
  intro l _
  apply (deviation_tail a _ (show 0 < δ*m/2 by positivity)).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (min_le_right _ _)) (sq_nonneg _)) (sq_nonneg _)

theorem tracking_limit (r : ℕ) (hd : 0 < δ) (hp : 0 < p) :
    ∀ᶠ m : ℕ in atTop, ∀ {c P t} (a : Strategy c P t r),
      (inputs c.Λ).real {ω | ¬∀ i ≤ m, |deviation a i ω| ≤ δ*m} ≤ p := by
  obtain ⟨D,hr⟩ := ((eventually_gt_atTop 0).and (eventual_small (4*r) hd)).exists
  filter_upwards [eventually_gt_atTop 0,
    eventual_small (4*D*(r:ℝ)^2) (show 0 < p*δ^2 by positivity)] with m hm hb
  intro c P t a
  apply (tracking_bound a hr.1 hr.2 hd hm).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg m)]

theorem price_limit (A : ℝ) (hd : 0 < δ) (hp : 0 < p) :
    ∀ᶠ m : ℕ in atTop, ∀ {c P t r} (a : Strategy c P t r), (∀ ω, |a.q ω| ≤ A) →
      (inputs c.Λ).real {ω | δ*m ≤ |(a.runs m).q ω - m*a.meanQ|} ≤ p := by
  filter_upwards [eventually_gt_atTop 0,eventual_small (A^2) (show 0 < p*δ^2 by positivity)]
    with m hm hb
  intro c P t r a ha
  apply (price_tail a ha m (show 0 < δ*m by positivity)).trans
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg m)]

end
end KPZ.Realize
