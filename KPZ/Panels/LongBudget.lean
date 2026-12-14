module

public import KPZ.Panels.GridPass

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction KPZ.Lattice Hull

def LongBudget (c : Setup) (P : ℕ) (ω : Inputs) (X : ℤ → ℤ) (N T : ℕ) (κ K Z : ℝ) :=
  ∃ G : ℕ → ℝ, Monotone G ∧ G 0 = 0 ∧ G (N/T) ≤ Z ∧
    ∀ i < blocks N T, ∀ a b, Active c P ω X N a → Active c P ω X N b →
      a.point.height ≤ b.point.height → i*T ≤ index c a → index c b < (i+3)*T →
      κ*travel c a b - K*((index c b:ℝ)-index c a) ≤
        debit c X ω b-debit c X ω a + (G (i+3)-G i)

def surcharge (c : Setup) (P R T : ℕ) (κ K f ξ : ℝ) (X : ℤ → ℤ) (ω : Inputs) (i : ℕ) :=
  ξ*T + 3*(f+|K|)*T * (bit (broad c X R T i) +
    bit (gridMiss c P R T κ K ξ (gridPoint c X T i) ω))

variable {c : Setup} {N i J P R T : ℕ} {X : ℤ → ℤ} {a b : Marked}
  {κ K f ξ Z δ : ℝ} {ω : Inputs} {F : ℕ → ℝ}

theorem surcharge_nonneg (hf : 0 ≤ f) (hξ : 0 ≤ ξ) :
    0 ≤ surcharge c P R T κ K f ξ X ω i :=
  add_nonneg (mul_nonneg hξ (Nat.cast_nonneg _)) (mul_nonneg (by positivity)
    (add_nonneg (bit_nonneg _) (bit_nonneg _)))

theorem surcharge_price (hX : steps X) (ht : 0 < T) (ha : Active c P ω X N a)
    (hb : Active c P ω X N b) (he : a.point.height ≤ b.point.height)
    (hl : i*T ≤ index c a) (hu : index c b < (i+3)*T)
    (hf : 0 ≤ f) (hξ : 0 ≤ ξ) (hm : Monotone F) (hh : control c P ω X N κ f F) (R : ℕ) :
    κ*travel c a b - K*((index c b:ℝ)-index c a) ≤
      debit c X ω b-debit c X ω a + (F ((i+3)*T)-F (i*T)) + surcharge c P R T κ K f ξ X ω i := by
  have h₁ := hm hl
  have h₂ := hm (Nat.succ_le_of_lt hu)
  have h₃ := index_le c he
  have h₄ := hm (Nat.le_succ_of_le h₃)
  unfold surcharge
  have hgood : 0 ≤ 3*(f+|K|)*(T:ℝ) := by positivity
  by_cases hx : broad c X R T i ∨ gridMiss c P R T κ K ξ (gridPoint c X T i) ω
  · have hw : 1 ≤ bit (broad c X R T i) +
        bit (gridMiss c P R T κ K ξ (gridPoint c X T i) ω) := by
      rcases hx with hx|hx
      · rw [bit_true hx]
        exact le_add_of_nonneg_right (bit_nonneg _)
      rw [bit_true hx]
      exact le_add_of_nonneg_left (bit_nonneg _)
    have hd : (index c b:ℝ)+1-index c a ≤ 3*T := by
      rw [add_mul] at hu
      rw [sub_le_iff_le_add]
      exact_mod_cast (show index c b+1 ≤ 3*T + index c a by omega)
    have hn : 0 ≤ (index c b:ℝ)-index c a := sub_nonneg.mpr (by exact_mod_cast h₃)
    linarith only [h₁,h₂,hh a b ha hb he,mul_le_mul_of_nonneg_left hw hgood,
      mul_le_mul_of_nonneg_left hd (add_nonneg hf (abs_nonneg K)),
      mul_le_mul_of_nonneg_right (neg_le_abs K) hn,abs_nonneg K,
      mul_nonneg hξ (Nat.cast_nonneg (α := ℝ) T)]
  have hs := price_pass hX ht ha hb he hl hu (not_or.mp hx).1 (not_or.mp hx).2
  have hz := mul_nonneg hgood (add_nonneg (bit_nonneg (broad c X R T i))
    (bit_nonneg (gridMiss c P R T κ K ξ (gridPoint c X T i) ω)))
  linarith only [hs,h₁,h₂,h₄,hz]

theorem accumulate (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (n : ℕ) :
    Monotone (fun i => ∑ j ∈ Finset.range (min i n), u j) ∧
    ∀ i < n, u i ≤ (∑ j ∈ Finset.range (min (i+3) n), u j) -
      ∑ j ∈ Finset.range (min i n), u j := by
  have hm : Monotone fun i => ∑ j ∈ Finset.range (min i n), u j :=
    fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_min_right _ h))
      (fun j _ _ => hu j)
  refine ⟨hm,?_⟩
  intro i hi
  have hv := hm (show i+1 ≤ i+3 by omega)
  simp only [min_eq_left hi.le,min_eq_left (Nat.succ_le_of_lt hi),
    Finset.sum_range_succ] at hv ⊢
  linarith only [hv]

theorem to_long (hX : steps X) (ht : 0 < T) (hf : 0 ≤ f) (hξ : 0 ≤ ξ)
    (hb : Budget c P ω X N κ f Z) (R : ℕ) :
    LongBudget c P ω X N T κ K (Z + ∑ i ∈ Finset.range (blocks N T),
      surcharge c P R T κ K f ξ X ω i) := by
  obtain ⟨F,hm,h₀,h₁,hh⟩ := hb
  let u := surcharge c P R T κ K f ξ X ω
  let G (i : ℕ) := F (i*T) + ∑ j ∈ Finset.range (min i (blocks N T)), u j
  obtain ⟨h₂,h₃⟩ := accumulate u (fun _ => surcharge_nonneg hf hξ) (blocks N T)
  refine ⟨G,fun i j hij => add_le_add (hm (Nat.mul_le_mul_right _ hij)) (h₂ hij),
    by simp [G,h₀],?_,?_⟩
  · unfold G
    rw [min_eq_right (blocks_le N T)]
    exact add_le_add ((hm (Nat.le_succ_of_le (Nat.div_mul_le_self N T))).trans h₁) le_rfl
  intro i hi a b ha hb he hl hu
  have h₄ := surcharge_price (K := K) hX ht ha hb he hl hu hf hξ hm hh R
  unfold G
  specialize h₃ i hi
  unfold u at h₃ ⊢
  linarith only [h₃,h₄]

theorem LongBudget.mono {Y : ℝ} (hb : LongBudget c P ω X N T κ K Z) (h : Z ≤ Y) :
    LongBudget c P ω X N T κ K Y := by
  obtain ⟨G,hm,h₀,h₁,he⟩ := hb
  exact ⟨_,hm,h₀,h₁.trans h,he⟩

theorem surcharge_sum (hf : 0 ≤ f) (hξ : 0 ≤ ξ)
    (hb : T*∑ i ∈ Finset.range (blocks N T), bit (broad c X R T i) ≤ δ*N)
    (hm : T*∑ i ∈ Finset.range (blocks N T),
      bit (gridMiss c P R T κ K ξ (gridPoint c X T i) ω) ≤ δ*N) :
    ∑ i ∈ Finset.range (blocks N T), surcharge c P R T κ K f ξ X ω i ≤
      (ξ+6*(f+|K|)*δ)*N := by
  have h₁ : (blocks N T:ℝ)*T ≤ N := by exact_mod_cast blocks_bound N T
  have h₂ : 0 ≤ f+|K| := by positivity
  simp only [surcharge,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    ← Finset.mul_sum,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left h₁ hξ,mul_le_mul_of_nonneg_left hb h₂,
    mul_le_mul_of_nonneg_left hm h₂]

theorem budget_transfer {U : Ultrafilter ℕ} {C : ℕ → Setup} {ε : ℝ}
    (hs : Spacing J P) (hK : Supports (U:Filter ℕ) C P κ K)
    (hf : 0 ≤ f) (hε : 0 < ε) (D : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ),
      OnEvents (inputs (C n).Λ) (fun N ω => ∀ X, steps X →
        (atRow (C n) X 0).natAbs ≤ N → variation (C n) X N ≤ D*N →
        ∀ Z, Budget (C n) P ω X N κ f Z → LongBudget (C n) P ω X N T κ K (Z+ε*N)) := by
  let δ := ε/(12*(f+|K|+1))
  have hd : 0 < δ := by unfold δ; positivity
  have he : ε/2+6*(f+|K|)*δ ≤ ε := by
    have ht : δ*(12*(f+|K|+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [ht,hd]
  obtain ⟨R,hR⟩ := exists_nat_gt (3*D/δ)
  have hr : 0 < (R:ℝ) := (show 0 ≤ 3*D/δ by positivity).trans_lt hR
  have h₁ := ((div_lt_iff₀ hd).mp hR).le
  filter_upwards [grid_misses hs hK R D (half_pos hε) hd,eventually_gt_atTop 0] with T ht ht'
  filter_upwards [ht] with n hn
  apply hn.eventual_mono
  filter_upwards [eventually_ge_atTop (4*T)] with N hN
  intro ω hω X hx hb hv Z hz
  apply (to_long (K := K) hx ht' hf (half_pos hε).le hz R).mono
  have hu : (variation (C n) X N:ℝ) ≤ D*N := by exact_mod_cast hv
  have hw : T*∑ i ∈ Finset.range (blocks N T), bit (broad (C n) X R T i) ≤ δ*N := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [broad_sum (C n) X R ht' hN,hu,
      mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) N)]
  exact add_le_add le_rfl ((surcharge_sum hf (half_pos hε).le hw (hω X hb hv)).trans
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)))

end
end KPZ.Panels
