module

public import KPZ.EnvelopeMarks.Uniform

@[expose] public section

namespace KPZ.EnvelopeMarks

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier Centered
noncomputable section

variable {t s : ℝ≥0} {x y : ℤ} {n : ℕ} {ξ q p δ L u a : ℝ}

open Fields.Contact Comparison.Endpoint

variable {α b C H K : ℝ}

theorem measurable_bin (α ξ b : ℝ) (t : ℝ≥0) (C K p u : ℝ) :
    MeasurableSet {ω | Bin α ξ b t C K p u ω} := by
  simp only [Bin, Set.ofPred_forall]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      (measurableSet_le measurable_const (measurable_Q0 _ _ _)).inter
        (measurableSet_le (continuous_abs.measurable.comp
          ((measurable_Q0 _ _ _).sub measurable_const)) measurable_const)

private theorem succeeds (h : Rates α ξ) (hb : b < 1) (ht : 1 ≤ t)
    (hC : 1 ≤ C) (hK : 1 ≤ K) (hp : 1 ≤ p) (ω : Slice) :
    ∃ n : ℕ, 1 ≤ n ∧ Bin α ξ b t C K p n ω := by
  let F := band 0 (3*t) ×ˢ band 0 (3*t)
  let f (p : ℤ × ℤ) := |Q0 t p.1 p.2 ω-B t (p.2-p.1)|
  obtain ⟨v,hv⟩ := (F.finite_toSet.image f).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 v)
  have hn' : 1 ≤ (n:ℝ) := (le_max_left _ _).trans hn.le
  refine ⟨n,by exact_mod_cast hn',?_⟩
  intro x y hx hy
  have he := h.sites ht le_rfl hx (hy.trans (mul_le_of_le_one_left t.coe_nonneg hb.le))
  have hd : |Q0 t x y ω-B t (y-x)| ≤ (n:ℝ) :=
    (hv (show f (x,y) ∈ f '' F from ⟨(x,y),he,rfl⟩)).trans ((le_max_right _ _).trans hn.le)
  constructor
  · have hl := (abs_le.mp hd).1
    have hh : (n:ℝ) ≤ C*n*realScale α t :=
      (le_mul_of_one_le_left (by positivity) hC).trans
        (le_mul_of_one_le_right (by positivity) (h.allowed ht).one)
    linarith only [hl,hh,div_le_self (B_nonneg t (y-x)) hC]
  apply hd.trans
  have hg := (self_le_rpow_of_one_le hn' hp).trans (rpow_le_rpow (by positivity)
    (le_add_of_nonneg_right (charge_nonneg α t (y-x))) (zero_le_one.trans hp))
  have h₀ := charge_nonneg α t (y-x)
  exact (hg.trans (le_mul_of_one_le_left (by positivity) hK)).trans
    (le_mul_of_one_le_right (by positivity)
      (scale_le h ht (y-x)))

theorem select (h : Rates α ξ) (hb : b < 1) (ht : 1 ≤ t)
    (hC : 1 ≤ C) (hK : 1 ≤ K) (hp : 1 ≤ p) (hH : 1 ≤ H)
    (hw : ∀ u : ℝ, 1 ≤ u → ∀ z : ℤ,
      Except (clocks t) (H*exp (-u)) (Witness α ξ b t C K p u z)) :
    ∃ Y : Slice → ℝ, Measurable Y ∧ (∀ ω, 1 ≤ Y ω) ∧
      (∀ v : ℝ, (clocks t).real {ω | v < Y ω} ≤ H*exp 1*exp (-(v/C))) ∧
      ∀ ω, Bin α ξ b t C K p (Y ω / C) ω := by
  let P (n : ℕ) (ω : Slice) := 1 ≤ n ∧ Bin α ξ b t C K p n ω
  obtain ⟨I,hI,hi⟩ := MarkedRows.select_first P
    (fun n => (MeasurableSet.const (1 ≤ n)).inter (measurable_bin _ _ _ _ _ _ _ _))
  have hg (ω : Slice) : P (I ω) ω := by
    obtain ⟨n,hn⟩ := succeeds h hb ht hC hK hp ω
    exact (hi ω n hn).2
  have hC' := zero_lt_one.trans_le hC
  refine ⟨fun ω => C*(I ω:ℝ),measurable_const.mul
    ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hI),
    fun ω => one_le_mul_of_one_le_of_one_le hC (by exact_mod_cast (hg ω).1),?_,?_⟩
  · intro v
    rw [mul_assoc,←exp_add]
    rcases le_total (v/C) 1 with hv|hv
    · apply le_trans (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _))
      rw [probReal_univ]
      exact one_le_mul_of_one_le_of_one_le hH (one_le_exp_iff.mpr (by linarith))
    let n := ⌊v/C⌋₊
    have hn : 1 ≤ n := Nat.le_floor (by simpa using hv)
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hh := (hw n hn' 0).imp fun _ he => he.1
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hh.trans
      (mul_le_mul_of_nonneg_left (exp_monotone ?_) (zero_le_one.trans hH)))
    · intro ω hω hf
      have hl := (Nat.cast_le.mpr ((hi ω n ⟨hn,hf⟩).1)).trans
        (Nat.floor_le (zero_le_one.trans hv))
      exact not_lt_of_ge ((le_div_iff₀' hC').mp hl) hω
    · unfold n
      linarith [Nat.lt_floor_add_one (v/C)]
  intro ω
  rw [mul_div_cancel_left₀ _ hC'.ne']
  exact (hg ω).2

end
end KPZ.EnvelopeMarks
