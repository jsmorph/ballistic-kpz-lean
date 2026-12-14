module

public import KPZ.Strip
public import KPZ.UniformScores
public import KPZ.Support.Dual

@[expose] public section

namespace KPZ.Short

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

def reaches (x y : ℤ) (d : ℝ) (r : History) : Prop :=
  ∃ k : ℕ, Leg r x y k ∧ d ≤ k

def longPath (x : ℤ) (n : ℕ) :=
  {ω : Slice | ∃ B w, Path (ω B) x w ∧ 10*n ≤ w.length}

theorem longPath_bound (x : ℤ) (n : ℕ) :
    (clocks n).real (longPath x n) ≤ exp (-(n : ℝ)) := by
  have hb := exp_bound' zero_le_one (le_refl 1) (show 0 < 2 by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hb
  have h := (word_bound n x (10*n)).trans (min_le_right _ _)
  apply le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top h)
  rw [ENNReal.toReal_ofReal (exp_pos _).le,exp_le_exp, NNReal.coe_natCast]
  push_cast
  nlinarith

theorem reaches_of_accurate {ω : Slice} (hc : Consistent ω) {x y : ℤ} {n : ℕ}
    (hs : ω ∉ longPath x n) {C d : ℝ}
    (ha : Accurate (y-x) n C (relabel (Equiv.addRight x) ω))
    (hd : d + C * shapeError n ≤ scoreShape (y-x : ℤ) n) :
    reaches x y d (ω (window x (10*n))) := by
  obtain ⟨k,hk,he⟩ := ha
  obtain ⟨B,w,p,e,s⟩ := score_has_path hk
  let F := boxes (Equiv.addRight x) B
  have h : Leg (ω F) x y k := by
    have hv := (show Leg (relabel (Equiv.addRight x) ω B) 0 (y-x) k from
      ⟨w,p,e,s.ge⟩).shift x
    simpa [relabel, F, List.map_map, Function.comp_def] using hv
  obtain ⟨u,hu,eu,su⟩ := h.mono
    (hc.sublist (Finset.subset_union_left (s₂ := window x (10*n))))
  have hl : u.length < 10*n := lt_of_not_ge (fun q => hs ⟨_,u,hu,q⟩)
  have hp := hu.localize (B := window x (10*n)) (fun i hi =>
    mem_window.mpr ((mem_window.mp hi).trans hl.le))
  rw [hc _ _ Finset.subset_union_right] at hp
  exact ⟨k, ⟨u,hp,eu,su⟩, by linarith [(abs_le.mp he).1]⟩

theorem reaches_bound {x y : ℤ} {n : ℕ} {q C d : ℝ}
    (hxy : |((y-x : ℤ) : ℝ)| ≤ q*n) (hd : d + C * shapeError n ≤ scoreShape (y-x : ℤ) n) :
    (historyLaw (window x (10*n)) n).real {r | ¬reaches x y d r} ≤
      (clocks n).real (interiorFailure q n C) + exp (-(n : ℝ)) := by
  rw [← (clocks_in n (window x (10*n))).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet,
    ← (relabel_clocks (Equiv.addRight x) n).measureReal_preimage
      (interiorFailure_measurable _ _ _).nullMeasurableSet]
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add le_rfl (longPath_bound x n)))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [clocks_consistent n] with ω hc
  intro h
  by_cases hs : ω ∈ longPath x n
  · exact Or.inr hs
  exact Or.inl ⟨y-x,hxy,fun ha => h (reaches_of_accurate hc hs ha hd)⟩


def part (b ε c : ℝ) (n : ℕ) := reaches ⌊c⌋ ⌊c+b*n⌋ ((profile b-ε)*n)

theorem rounded_bounds {b q ε : ℝ} (hb : |b| < q) (hq : q < 1) (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℝ,
      let x := ⌊c+b*n⌋ - ⌊c⌋
      |(x : ℝ)| ≤ q*n ∧ (profile b-ε)*n + C * shapeError n ≤ scoreShape x n := by
  obtain ⟨δ,hδ,hp⟩ := Metric.continuousAt_iff.mp (profile_continuousAt (hb.trans hq))
    (ε/2) (by positivity)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hi := ht.const_div_atTop 1
  filter_upwards [ht.eventually (eventually_gt_atTop 0), hi.eventually (gt_mem_nhds hδ),
    hi.eventually (gt_mem_nhds (sub_pos.mpr hb)),
    ht.eventually (shapeError_eventually C (show 0 < ε/2 by positivity))]
      with n hn hδn hqn he
  intro c
  let x := ⌊c+b*n⌋ - ⌊c⌋
  have hx : |(x : ℝ) - b*n| < 1 := by
    rw [abs_lt]
    simp only [x, Int.cast_sub]
    constructor <;> linarith [Int.floor_le c, Int.lt_floor_add_one c, Int.floor_le (c+b*n),
      Int.lt_floor_add_one (c+b*n)]
  have hu : |(x : ℝ) / n - b| < 1 / n := by
    rw [div_sub' hn.ne', abs_div, abs_of_pos hn, div_lt_div_iff_of_pos_right hn]
    simpa only [mul_comm b] using hx
  have hm := hp (x := (x : ℝ)/n) (by rw [Real.dist_eq]; exact hu.trans hδn)
  rw [Real.dist_eq] at hm
  constructor
  · have ha := abs_sub_abs_le_abs_sub ((x : ℝ)/n) b
    have hu' : |(x : ℝ)/n| ≤ q := by linarith [hu.trans hqn]
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn] at hu'
    exact hu'
  · change _ ≤ (n : ℝ) * profile ((x : ℝ) / n)
    linarith [mul_le_mul_of_nonneg_left (abs_lt.mp hm).1.le hn.le]

theorem part_bound {b ε δ : ℝ} (hb : |b| < 1) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℝ,
      (historyLaw (window ⌊c⌋ (10*n)) n).real {r | ¬part b ε c n r} ≤ δ := by
  obtain ⟨q,hbq,hq⟩ := exists_between hb
  obtain ⟨C,_,hC⟩ := interior_scores hq zero_lt_one
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hz := (ht.const_div_atTop C).add (tendsto_exp_neg_atTop_nhds_zero.comp ht)
  rw [zero_add] at hz
  filter_upwards [rounded_bounds hbq hq hε C, ht.eventually (eventually_ge_atTop 2),
    hz.eventually_le_const hδ] with n hn ht' hδn
  intro c
  have h := hC n (by simpa using ht')
  rw [NNReal.coe_natCast,rpow_neg_one,← div_eq_mul_inv] at h
  exact (reaches_bound (hn c).1 (hn c).2).trans ((add_le_add h le_rfl).trans hδn)

end
end KPZ.Short
