module

public import KPZ.PressureBlocks.Savings

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real
open scoped Witness

variable {α ρ a z ε δ θ L : ℝ} {S U : Set ℤ} {n : ℕ} {D : Box}

def priceLayer (θ : ℝ) (j : ℕ) := ((j:ℝ)+1)/(4*θ)

def layers (θ a : ℝ) (S U : Set ℤ) (r : Rows) : ℝ≥0∞ :=
  ∑' j : ℕ, (crossing S U (-(priceLayer θ j*a))).indicator
    (fun _ => factor (j+1)) r

theorem gain_layers {m k : ℕ} {r : Rows} (h : Visit r S U m k)
    (hθ : 0 < θ) (ha : 0 < a) (he : 1/2 < θ/a*(k-speed*m)) :
    gain (θ/a) m k ≤ layers θ a S U r := by
  let x := θ/a*((k:ℝ)-speed*m)
  let j := ⌊x⌋₊
  have hx : 1/2 < x := he
  have hj : (j:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hv : priceLayer θ j*a < k-speed*m := by
    rw [← mul_lt_mul_iff_right₀ (div_pos hθ ha)]
    have hy : θ/a*(priceLayer θ j*a) = ((j:ℝ)+1)/4 := by
      unfold priceLayer
      field_simp
    rw [hy]
    change _ < x
    linarith
  have hw : r ∈ crossing S U (-(priceLayer θ j*a)) := ⟨m,k,h,by linarith⟩
  apply le_trans _ (le_tsum _ j)
  rw [Set.indicator_of_mem hw]
  exact factor_mono (Nat.lt_floor_add_one x).le

theorem gain_split {m k : ℕ} {r : Rows} {E : Set Rows}
    (h : Visit r S U m k) (hθ : 0 < θ) (ha : 0 < a) (he : speed*m-k < ε*a → r ∈ E) :
    gain (θ/a) m k ≤ factor (-(θ*ε)) + E.indicator (fun _ => factor (1/2)) r +
      layers θ a S U r := by
  by_cases hl : 1/2 < θ/a*(k-speed*m)
  · exact (gain_layers h hθ ha hl).trans (le_add_self)
  apply le_add_right
  by_cases hc : speed*m-k < ε*a
  · rw [Set.indicator_of_mem (he hc)]
    exact (factor_mono (le_of_not_gt hl)).trans le_add_self
  apply le_add_right
  apply factor_mono
  calc
    _ ≤ θ/a*(-(ε*a)) := mul_le_mul_of_nonneg_left (by linarith) (div_pos hθ ha).le
    _ = _ := by field_simp

theorem layer_sum (hδ : 0 < δ) (hL : 0 < L) :
    ∃ C : ℝ, 2 ≤ C ∧
      (∑' j : ℕ, factor ((j:ℝ)+1) * ENNReal.ofReal (L*exp (-C*(j+1)))) ≤
        ENNReal.ofReal δ := by
  let r := exp (-1)
  have hr : 0 < r := exp_pos _
  have hs : Summable (fun j : ℕ => r^j) :=
    summable_geometric_of_lt_one hr.le (exp_lt_one_iff.mpr (by norm_num))
  have ht := (tendsto_exp_atBot.const_mul L).mul_const (∑' j : ℕ, r^j)
  rw [mul_zero,zero_mul] at ht
  obtain ⟨b,hb,hb'⟩ := ((eventually_le_atBot (-1:ℝ)).and (ht.eventually (gt_mem_nhds hδ))).exists
  refine ⟨1-b,by linarith,?_⟩
  apply le_trans (b := ∑' j : ℕ, ENNReal.ofReal (L*exp b) * ENNReal.ofReal (r^j))
  · apply tsum_le_tsum
    intro j
    dsimp only
    rw [factor,← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold r
    rw [← exp_nat_mul,mul_left_comm,mul_assoc,← exp_add,← exp_add]
    apply mul_le_mul_of_nonneg_left _ hL.le
    apply exp_monotone
    linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg j : 0 ≤ (j:ℝ))]
  rw [ENNReal.tsum_mul_left,← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hb'.le


namespace Failure

theorem layer_cost (hα : 0 < α) (hρ : 0 < ρ) (hθ : 0 < θ) (hδ : 0 < δ) :
    ∀ᶠ F in large α ρ, ∀ n : ℕ, n ≤ F.m → ∀ D : Box, ∀ S U : Set ℤ,
      Short S F.W ∨ Short U F.W →
      (∫⁻ r, layers θ F.a S U r ∂law D n) ≤ ENNReal.ofReal δ := by
  obtain ⟨L,hL,hs⟩ := savings hα hρ (by positivity : 0 < 1/(4*θ))
  obtain ⟨C,hC,he⟩ := layer_sum hδ hL
  filter_upwards [hs,tendsto_K.eventually_ge_atTop (8*C*θ)] with F hs hK n hn D S U hSU
  unfold layers
  rw [lintegral_tsum (fun _ => Measurable.of_discrete.aemeasurable)]
  apply le_trans _ he
  apply tsum_le_tsum
  intro j
  dsimp only
  rw [lintegral_indicator_const MeasurableSet.of_discrete]
  apply mul_le_mul_right
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  apply (crossing_prob (h := 0) (Nat.zero_add n).le D S U _).trans
  have hj : 1/(4*θ) ≤ priceLayer θ j :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)
  apply (hs _ hn _ _ hSU _ hj).trans
  apply mul_le_mul_of_nonneg_left _ hL.le
  apply exp_monotone
  rw [priceLayer,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ (j:ℝ)+1)]

theorem layer_bound {T : Rows → ℝ≥0∞} {E : Set Rows}
    (hl : (∫⁻ r, layers θ a S U r ∂law D n) ≤ ENNReal.ofReal δ)
    (hδ : 0 < δ)
    (ht : ∀ r, T r ≤ factor (-(θ*ε)) + E.indicator (fun _ => factor (1/2)) r +
      layers θ a S U r) :
    (∫⁻ r, T r ∂law D n) ≤ ENNReal.ofReal
      (exp (-(θ*ε)) + exp (1/2)*(law D n).real E + δ) := by
  apply (lintegral_mono ht).trans
  rw [lintegral_add_left Measurable.of_discrete,lintegral_add_left Measurable.of_discrete,
    lintegral_const,measure_univ,mul_one,lintegral_indicator_const MeasurableSet.of_discrete,
    ENNReal.ofReal_add (by positivity) hδ.le,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (exp_pos _).le,ofReal_measureReal]
  exact add_le_add le_rfl hl

def MomentBound (F : Failure α ρ) (θ ε δ : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ F.m → ∀ D : Box, ∀ S U : Set ℤ, Short S F.W ∨ Short U F.W →
    meanFree D n (θ/F.a) S U ≤ ENNReal.ofReal (exp (-(θ*ε)) +
      exp (1/2)*(law D n).real (crossing S U (ε*F.a)) + δ) ∧
    meanFixed D n (θ/F.a) S U ≤ ENNReal.ofReal (exp (-(θ*ε)) +
      exp (1/2)*(law D n).real (direct S U (ε*F.a)) + δ)

theorem moment_bound (hα : 0 < α) (hρ : 0 < ρ) (hθ : 0 < θ) (ε : ℝ) (hδ : 0 < δ) :
    ∀ᶠ F in large α ρ, F.MomentBound θ ε δ := by
  filter_upwards [layer_cost hα hρ hθ hδ] with F hl n hn D S U hSU
  constructor
  · apply layer_bound (hl _ hn _ _ _ hSU) hδ
    intro r
    apply free_le
    exact fun m k h => gain_split h hθ F.a_pos (fun he => ⟨m,k,h,he⟩)
  · apply layer_bound (hl _ hn _ _ _ hSU) hδ
    intro r
    apply fixed_le
    exact fun x hx y hy k h =>
      gain_split ⟨r,⟨[],[],by simp⟩,rfl,x,hx,y,hy,h⟩ hθ F.a_pos
        (fun he => ⟨x,hx,y,hy,k,h,he⟩)

end Failure

end
end KPZ.PressureBlocks
