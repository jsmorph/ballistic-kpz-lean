module

public import KPZ.Slow.Count

@[expose] public section

namespace KPZ.SlowIntervals

open MeasureTheory Set Filter Penalty Road Local Junction Tests Activation Trials Access
open scoped Classical
noncomputable section

variable {c : Setup} {J P T B t R r Q m N i : ℕ} {z x : Point} {ω : Inputs}
  {k : ℤ} {H p A v u L ε : ℝ} {Z : Finset Point} {S : Set Point} {G D : Inputs → ℝ}

def rate (R Q : ℕ) (L r : ℝ) :=
  2*L^2/r + (2*(R:ℝ)*Q+1)*classes R Q*L^2*threshold r

theorem rate_small (R Q : ℕ) (L : ℝ) : Tendsto (rate R Q L) atTop (nhds 0) := by
  unfold rate
  simpa using ((tendsto_const_nhds (x := 2*L^2)).div_atTop tendsto_id).add
    (threshold_small.const_mul ((2*(R:ℝ)*Q+1)*classes R Q*L^2))

theorem expected (hB : nodeRadius P ≤ B) (hT : B ≤ T) (hQ : T ≤ Q*B)
    (ht : t ≤ T) (ht' : 4*nodeRadius P < t) (hv : v ≤ R)
    (hg : UnitTest G) (hm : ∀ z ∈ Z, Increasing (zone c T B t R z) G)
    (hr : 0 < r) (hc : (Z.card:ℝ) ≤ (L*m)^2) (u : ℝ)
    (hp : (∫ ω, G ω ∂inputs c.Λ) ≤ L^2/r) :
    (∫ ω, opportunities c P T B t R r Q v u G Z ω ∂inputs c.Λ) ≤
      (2*(R:ℝ)*Q+1)*classes R Q*L^2*threshold r*m := by
  unfold opportunities
  rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ (fun _ _ =>
    (hit_unit hg _ _ _ _ _ _ _ _ _ _).int _))]
  apply (Finset.sum_le_sum fun k hk =>
    one_offset hB hT hQ ht ht' (choice_bound hv hk) hg hm hr hc hp u).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have h := threshold_pos (show (0:ℝ) < r by positivity)
  have h₁ : 0 ≤ classes R Q := sq_nonneg _
  have h₂ : ((choices B t R Q v).card:ℝ) ≤ 2*R*Q+1 := by exact_mod_cast choices_card B t R Q v
  exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq (by ring)

theorem sum_inside {I : Finset ℕ} {K : Finset ℤ} {f : ℕ → Point} {g : ℕ → ℤ}
    (hf : Function.Injective f) (hz : ∀ i ∈ I, f i ∈ Z) (hk : ∀ i ∈ I, g i ∈ K)
    (F : Point → ℤ → ℝ) (hn : ∀ z k, 0 ≤ F z k) :
    ∑ i ∈ I, F (f i) (g i) ≤ ∑ k ∈ K, ∑ z ∈ Z, F z k := by
  rw [Finset.sum_comm]
  have h : I.image f ⊆ Z := Finset.image_subset_iff.mpr hz
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ =>
    Finset.sum_nonneg (fun _ _ => hn _ _)))
  rw [Finset.sum_image hf.injOn]
  exact Finset.sum_le_sum fun i hi =>
    Finset.single_le_sum (f := F (f i)) (fun _ _ => hn _ _) (hk i hi)

theorem chosen_le (hG : UnitTest G) {Y : ℤ → ℤ} {I : Finset ℕ}
    (hz : ∀ i ∈ I, place c Y T B i ∈ Z)
    (hk : ∀ i ∈ I, offset c Y T B i ∈ choices B t R Q v)
    (P r : ℕ) (u : ℝ) (ω : Inputs) :
    ∑ i ∈ I, hit c P T B t R r u G (place c Y T B i) (offset c Y T B i) ω ≤
      opportunities c P T B t R r Q v u G Z ω := by
  exact sum_inside (place_injective _ _ _ _) hz hk (fun z k => hit c P T B t R r u G z k ω)
    fun z k => ((hit_unit hG c P T B t R r u z k).bounds ω).1

end
end KPZ.SlowIntervals
