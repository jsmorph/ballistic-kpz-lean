module

public import KPZ.Approach.Theorem
public import KPZ.TrialLimit

@[expose] public section

namespace KPZ

open Filter
open scoped NNReal
noncomputable section

theorem fast_strip {b m : ℝ} (hb : |b| < 1) (hm : m = slopePlus b ∨ m = slopeMinus b) :
    FastStrip b m := by
  intro R C ε q hR _ he hq
  let r : ℝ := 1-min q 1
  have hr : 0 ≤ r := sub_nonneg.mpr (min_le_right _ _)
  have hr' : r < 1 := sub_lt_self _ (lt_min hq zero_lt_one)
  have hm' : m ∈ Set.Icc (slopePlus b) (slopeMinus b) := by
    rcases hm with rfl|rfl
    · exact ⟨le_rfl,slope_order hb⟩
    · exact ⟨slope_order hb,le_rfl⟩
  obtain ⟨η,hη,hcost⟩ := trial_allowance hr hr' he
  obtain ⟨D,_,happ⟩ := approach hb hm hR hη
  filter_upwards [eventually_gt_atTop 0,happ,trial_small hr hr' he (tiltSpeed_nonneg (-m)) C D]
    with s hs ha hsmall n _ hn τ hτ ht
  obtain ⟨x,hx,hf⟩ := ha τ hτ ht
  by_contra! hprob
  have ha' : Monotone (fun j : ℕ => D*s*(j+1)) := by
    intro i j hij
    dsimp
    gcongr
  have hu (j : ℕ) (hj : j < s) : D*s*(j+1)+n ≤ D*s*s+n := by
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hj) _
  have h := trial_inequality hb hm' hs he hη ha' hu hx hf
    (sub_le_sub_left ((min_le_left q 1).trans hprob) 1)
  linarith [hsmall n hn τ ht,hcost s]

end
end KPZ
