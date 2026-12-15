module

public import KPZ.Offers.Ratio
public import KPZ.ClockPath.Counts

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

open Comparison.Endpoint

def combine (J K : Prizes) (τ : ℝ) : Prizes where
  indices := (J.indices.image (fun i => 2*i)) ∪ K.indices.image (fun i => 2*i+1)
  nonempty := (J.nonempty.image _).mono Finset.subset_union_left
  site i := if i%2=0 then J.site (i/2) else K.site (i/2)
  reward i := if i%2=0 then J.reward (i/2) else K.reward (i/2)+τ

variable {J P : Prizes} {τ W : ℝ} {i : ℤ} {ω : Slice}

theorem combine_card (J P : Prizes) (τ : ℝ) :
    (combine J P τ).indices.card ≤ J.indices.card + P.indices.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

theorem even (P : Prizes) (τ : ℝ) (hi : i ∈ J.indices) :
    2*i ∈ (combine J P τ).indices ∧ (combine J P τ).site (2*i) = J.site i ∧
      (combine J P τ).reward (2*i) = J.reward i := by
  refine ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem (fun i => 2*i) hi),?_⟩
  simp [combine,show 2*i/2=i by omega]

theorem odd (J : Prizes) (τ : ℝ) (hi : i ∈ P.indices) :
    2*i+1 ∈ (combine J P τ).indices ∧ (combine J P τ).site (2*i+1) = P.site i ∧
      (combine J P τ).reward (2*i+1) = P.reward i + τ := by
  refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => 2*i+1) hi),?_⟩
  simp [combine,show (2*i+1)/2=i by omega]

theorem combine_max (J P : Prizes) (τ : ℝ) (ω : Slice) :
    (combine J P τ).free ω = max (J.free ω) (P.free ω+τ) := by
  apply le_antisymm
  · obtain ⟨i,hi,h⟩ := (combine J P τ).free_attained ω
    rw [h]
    rcases Finset.mem_union.mp hi with hx | hx
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      rw [(even P τ hj).2.1,(even P τ hj).2.2]
      exact le_max_of_le_left (J.le_free hj ω)
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      rw [(odd J τ hj).2.1,(odd J τ hj).2.2,← add_assoc]
      exact le_max_of_le_right (add_le_add_left (P.le_free hj ω) _)
  apply max_le
  · obtain ⟨i,hi,h⟩ := J.free_attained ω
    rw [h,← (even P τ hi).2.1,← (even P τ hi).2.2]
    exact Prizes.le_free (even P τ hi).1 ω
  obtain ⟨i,hi,h⟩ := P.free_attained ω
  rw [h,add_assoc,← (odd J τ hi).2.1,← (odd J τ hi).2.2]
  exact Prizes.le_free (odd J τ hi).1 ω

theorem start (hi : i ∈ J.indices) (hd : ∀ x, FiniteDepth ω x) (hc : Consistent ω)
    (h : J.free ω ≤ flatLevel (J.site i) ω + J.reward i + A) :
    Contender J ω Intervals.empty A (J.site i) := by
  obtain ⟨j,hj⟩ := freeEnd_exists (hd (J.site i))
  obtain ⟨w,hw,_,hs⟩ := Segment.attained hc (hd _) hj
  exact ⟨i,hi,w,hw,by rw [hs]; exact h,[],w,rfl,Eventually.of_forall fun _ => .nil _,rfl⟩

def Separated (J P : Prizes) (W : ℝ) :=
  ∀ i ∈ J.indices, ∀ j ∈ P.indices, W ≤ |(J.site i:ℝ)-P.site j|

theorem separated (h : Separated J P D) (hw : W < D)
    (hc : ∀ τ : ℝ, Except process p (Simultaneous (combine J P τ) N A W)) (τ : ℝ) :
    (clocks N).real {ω | |J.free ω-P.free ω-τ| ≤ A} ≤ p := by
  have hm : MeasurableSet {ω | |J.free ω-P.free ω-τ| ≤ A} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [← (ClockPath.history_law N).measureReal_preimage hm.nullMeasurableSet]
  apply le_trans _ (hc τ)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  have hμ := ClockPath.history_law N
  filter_upwards [hμ.quasiMeasurePreserving.ae (clocks_consistent _),
    ClockPath.exact_history N,cut_depth 0 N] with ξ he heq hd hh hs
  let ω := Histories ξ N
  have hω : ∀ x, FiniteDepth ω x := by
    dsimp only [ω,Histories]
    rw [heq]
    exact hd
  change |J.free ω-P.free ω-τ| ≤ A at hh
  obtain ⟨i,hi,h₁⟩ := J.free_attained ω
  obtain ⟨j,hj,h₂⟩ := P.free_attained ω
  have he₁ := even P τ hi
  have he₂ := odd J τ hj
  have hx : Contender (combine J P τ) ω Intervals.empty A (J.site i) := by
    rw [← he₁.2.1]
    apply start he₁.1 hω he
    rw [combine_max,he₁.2.1,he₁.2.2,← h₁]
    exact max_le (by linarith [abs_nonneg (J.free ω-P.free ω-τ)]) (by linarith [abs_le.mp hh])
  have hy : Contender (combine J P τ) ω Intervals.empty A (P.site j) := by
    rw [← he₂.2.1]
    apply start he₂.1 hω he
    rw [combine_max,he₂.2.1,he₂.2.2,← add_assoc,← h₂]
    exact max_le (by linarith [abs_le.mp hh]) (by linarith [abs_nonneg (J.free ω-P.free ω-τ)])
  have h₀ : AtCut ξ 0 Intervals.empty := Or.inl (ClockPath.history_zero le_rfl ξ).symm
  exact hw.not_ge ((h i hi j hj).trans (hs ⟨le_rfl,N.coe_nonneg⟩ h₀ h₀ hx hy))

end
end KPZ.Offers
