module

public import KPZ.Panels.Width

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Junction Comparison Savings

variable {N T m d a b : ℕ} {c : Setup} {X : ℤ → ℤ} {M E u v : ℝ}
  {S : Finset Point}

theorem piece_cost (hm : 0 ≤ M) (hT : 0 < T) (hab : a ≤ b) (hb : b ≤ N)
    (ht : b ≤ a+T) (he : excess M (segment c X a b) ≤ E) (σ : Signs (N/T+1)) :
    |(center c X (shearing T M σ) b).1-(center c X (shearing T M σ) a).1| ≤
      M*((b:ℝ)-a)-(signedMove c X T σ b-signedMove c X T σ a)+4*E := by
  let i := a/T
  have h₁ : i*T ≤ a := Nat.div_mul_le_self _ _
  have h₂ : a < (i+1)*T := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ a hT
  have hi : i < N/T+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hT).mpr (h₁.trans (hab.trans hb)))
  have h₀ := (excess_nonneg _ _).trans he
  rcases le_total b ((i+1)*T) with hl|hl
  · exact (one_block hm hab he σ hi h₁ hl).trans (by linarith only [h₀])
  have hj : i+1 < N/T+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hT).mpr (hl.trans hb))
  have hk : b ≤ (i+1+1)*T := by rw [Nat.succ_mul]; omega
  have ha := one_block hm h₂.le ((excess_mono (segment_mono le_rfl hl)).trans he)
    σ hi h₁ le_rfl
  have hb' := one_block hm hl ((excess_mono (segment_mono h₂.le le_rfl)).trans he)
    σ hj le_rfl hk
  apply (abs_sub_le _ (center c X (shearing T M σ) ((i+1)*T)).1 _).trans
  linarith only [ha,hb']

theorem prepend (hm : 0 ≤ M) (hT : 0 < T) (hab : a ≤ b) (hb : b ≤ N)
    (ht : b ≤ a+m) (hl : m ≤ T) (he : excess M (segment c X a b) ≤ E)
    (σ : Signs (N/T+1))
    (h : Cover (coords true (shearing T M σ)) (width M m d)
      (center c X (shearing T M σ) b) u v S) :
    Cover (coords true (shearing T M σ)) (width M m d) (center c X (shearing T M σ) a)
      (u+M*((b:ℝ)-a)-(signedMove c X T σ b-signedMove c X T σ a)+8*E)
      (v+((b:ℝ)-a)) (thick d (segment c X a b) ∪ S) := by
  have h₁ := piece_cost hm hT hab hb (by omega) he σ
  have h₂ : Cover (coords true (shearing T M σ)) (width M m d)
      (center c X (shearing T M σ) a)
      (u+M*((b:ℝ)-a)-(signedMove c X T σ b-signedMove c X T σ a)+4*E)
      (v+((b:ℝ)-a)) S := by
    apply h.change_start
    · linarith only [h₁]
    simp only [center,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab)),add_comm]
    exact le_rfl
  have hs := sweep (W := thick d (segment c X a b)) h₂ ((excess_nonneg _ _).trans he)
    (fun _ hp => shear_near hm hab ht he hp T σ)
  exact cover_mono hs (by linarith) le_rfl

theorem segment_join (ha : a ≤ b) (hb : b ≤ N) :
    segment c X a N = segment c X a b ∪ segment c X b N := by
  rw [segment,segment,segment,← Finset.image_union]
  congr 1
  ext x
  have h₁ := (layer_mono c).monotone ha
  have h₂ := (layer_mono c).monotone hb
  simp only [Finset.mem_union,Finset.mem_Icc]
  omega

theorem thick_join (ha : a ≤ b) (hb : b ≤ N) (d : ℕ) :
    thick d (segment c X a N) =
      thick d (segment c X a b) ∪ thick d (segment c X b N) := by
  rw [segment_join ha hb,thick,thick,thick,Finset.union_biUnion]

theorem segment_same (c : Setup) (X : ℤ → ℤ) (a : ℕ) :
    segment c X a a = {sample c X a} := by simp [segment,tile_sample]

theorem excess_same (c : Setup) (X : ℤ → ℤ) (a : ℕ) (M : ℝ) :
    excess M (segment c X a a) ≤ 0 := by
  apply excess_le le_rfl
  simp [segment_same,speedGap]

end
end KPZ.Panels
