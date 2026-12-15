module

public import KPZ.SlabGraph.Comparison

@[expose] public section

namespace KPZ.SlabGraph

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields BoxBounds Comparison.Endpoint
noncomputable section

variable {n s : ℕ} {a b A u v C D K q δ ε : ℝ} {x y : ℤ}

open Response

variable {ρ L : ℝ}

theorem slab (hA : 1 ≤ A) (hb : 0 < b) (hb' : b < 1) (hq : 8 ≤ q) (hL : 1 ≤ L)
    (hρ : ρ ≤ 1/4) (hρ' : ρ ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ s : ℕ in atTop, ∀ m : ℕ, 20*s ≤ m →
      ∀ f : ℝ≥0 → ℝ, BoxBounds.Profile A f s → CenteredEstimate s (f s) b q L →
      ∀ n : ℕ, 1 ≤ n → ∀ x : ℤ, |(x:ℝ)|/((n:ℝ)*s) ≤ ρ*width (f s/s)/4 →
        (∀ h : ℤ, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
          NormBound (grid s n) (centeredValue n s m (f s) b h x) p (C*p.toReal^(q-1)*√n)) ∧
        ∀ M : ℝ, variance (average n s m (f s) b M x) (grid s n) / n ≤ δ := by
  obtain ⟨C,hC,h⟩ := comparison hA hb hb' hq hL
  refine ⟨C,hC,fun δ hδ => ?_⟩
  filter_upwards [h δ hδ,eventually_ge_atTop 1] with s hs hs' m hm f hf hc n hn x hx
  have ha : Scale A s (f s) := by
    simpa only [NNReal.coe_natCast] using hf.scale hA (Nat.one_le_cast.mpr hs') le_rfl
  have hest := hs m hm _ ha hc n hn x (direction hρ hρ' hb ha hn hx)
  exact ⟨fun i p hp => (hest.1 i).2 p (one_le_two.trans hp),hest.2⟩

theorem gain_limit (hA : 1 ≤ A) (hb : 0 < b) (hb' : b < 1) (hq : 8 ≤ q) (hL : 1 ≤ L)
    (hρ : ρ ≤ 1/4) (hρ' : ρ ≤ b) {ι : Type*} {l : Filter ι} {s m n : ι → ℕ}
    {f : ι → ℝ≥0 → ℝ} {x : ι → ℤ} (hs : Tendsto s l atTop)
    (h : ∀ᶠ i in l, 20*s i ≤ m i ∧ BoxBounds.Profile A (f i) (s i) ∧
      CenteredEstimate (s i) (f i (s i)) b q L ∧ 1 ≤ n i ∧
      |(x i:ℝ)|/((n i:ℝ)*s i) ≤ ρ*width (f i (s i)/s i)/4) (M : ι → ℝ) :
    Tendsto (fun i => variance (average (n i) (s i) (m i) (f i (s i)) b (M i) (x i))
      (grid (s i) (n i)) / n i) l (𝓝 0) := by
  obtain ⟨_,_,ht⟩ := slab hA hb hb' hq hL hρ hρ'
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun i =>
    ha.trans_le (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _)),?_⟩
  intro c hc
  filter_upwards [h,hs.eventually (ht (c/2) (half_pos hc))] with i hi hi'
  obtain ⟨hm,hf,hc',hn,hx⟩ := hi
  exact ((hi' (m i) hm (f i) hf hc' (n i) hn (x i) hx).2 (M i)).trans_lt (half_lt_self hc)

end

end KPZ.SlabGraph
