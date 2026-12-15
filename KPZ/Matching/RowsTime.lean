module

public import KPZ.Matching.Confined

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open ShortRows

variable {N : ℝ≥0} {T : Scale} {w : Window} {ℓ : ℕ} {R : Set ℝ}
    {s : Row → ℝ} {Y Z U : Pair} {y z u : Input} {a b D δ H e p C η L : ℝ}
    {m x : ℤ}

structure Dyadic (T : Scale) (w : Window) (ℓ : ℕ) : Prop extends Covers T w where
  high : 1 ≤ ℓ
  scale : T.r = 2^ℓ

theorem tile_after (h : ⌊a⌋ ≤ m) : a < (m:ℝ)+1 := by
  have he : a < ((m+1:ℤ):ℝ) := Int.floor_lt.mp (by omega)
  simpa using he

theorem tile_before (h : m < ⌈b⌉) : (m:ℝ) < b := Int.lt_ceil.mp h

theorem Covers.near (h : Covers T w) (hm : ⌊a⌋ ≤ m) (hn : m < ⌈b⌉)
    (ha : -(T.r:ℝ) ≤ a) (hb : b ≤ T.r) (hx : NearZero T.r T.D x) :
    (m,x) ∈ w.box := by
  have h₁ : -(w.radius:ℤ) ≤ m :=
    le_trans (Int.le_floor.mpr (by rw [Int.cast_neg,Int.cast_natCast,h.radius]; exact ha)) hm
  have h₂ : m < (w.radius:ℤ) :=
    hn.trans_le (Int.ceil_le.mpr (by rw [Int.cast_natCast,h.radius]; exact hb))
  exact ⟨h₁,h₂,h.in_box.mpr (by rw [sub_zero]; exact hx)⟩

theorem Covers.out (h : Covers T w) (hm : ⌊a⌋ ≤ m) (hn : m < ⌈b⌉)
    (h₀ : b ≤ -(T.r:ℝ) ∨ T.r ≤ a) : (m,x) ∉ w.box := by
  intro hi
  have h₁ : -(w.radius:ℝ) ≤ m := by exact_mod_cast (show -(w.radius:ℤ) ≤ m from hi.1)
  have h₂ : (m:ℝ)+1 ≤ w.radius := by
    exact_mod_cast (Int.add_one_le_iff.mpr (show m < (w.radius:ℤ) from hi.2.1))
  rw [h.radius] at h₁ h₂
  rcases h₀ with h₀|h₀ <;> linarith only [tile_before hn,tile_after hm,h₀,h₁,h₂]

theorem Covers.no_hole (h : Covers T w) (hm : ⌊a⌋ ≤ m) (hn : m < ⌈b⌉)
    (h₀ : b ≤ -T.gate ∨ T.gate ≤ a) : (m,x) ∉ w.hole := by
  intro hi
  have h₁ : -(w.height:ℝ) ≤ m := by exact_mod_cast (show -(w.height:ℤ) ≤ m from hi.1)
  have h₂ : (m:ℝ)+1 ≤ w.height := by
    exact_mod_cast (Int.add_one_le_iff.mpr (show m < (w.height:ℤ) from hi.2.1))
  rw [h.height] at h₁ h₂
  rcases h₀ with h₀|h₀ <;> linarith only [tile_before hn,tile_after hm,h₀,h₁,h₂]

theorem Dyadic.active (h : Dyadic T w ℓ) (hm : (m,x) ∈ Recipe.Config.rows ℓ) :
    -2*(T.r:ℝ) ≤ m ∧ (m:ℝ)+1 ≤ 2*T.r ∧ ((m:ℝ)+1 ≤ -(T.r:ℝ)/2 ∨ (T.r:ℝ)/2 ≤ m) := by
  have hs := h.scale
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show ℓ ≠ 0 by have := h.high; omega)
  have hn : (m,x) ∈ Shell.band (2^(k+1+1)) ∧ (m,x) ∉ Shell.band (2^k) := by
    rcases hm with h₁|h₁
    · exact ⟨Shell.region_mono (Nat.le_succ _) h₁,
        fun h₂ => Set.disjoint_left.mp (Shell.region_disjoint (Nat.lt_succ_self k)) h₂ h₁⟩
    · exact ⟨Shell.region_mono le_rfl h₁,
        fun h₂ => Set.disjoint_left.mp (Shell.region_disjoint (by omega : k < k+1+1)) h₂ h₁⟩
  have h₁ : -(2:ℝ)^(k+1+1) ≤ m := by exact_mod_cast hn.1.1
  have h₂ : (m:ℝ)+1 ≤ 2^(k+1+1) := by exact_mod_cast Int.add_one_le_iff.mpr hn.1.2
  have h₃ : m+1 ≤ -(2:ℤ)^k ∨ (2:ℤ)^k ≤ m := by
    have hh := hn.2
    simp only [Shell.band,Set.mem_ofPred_eq,Nat.cast_pow,Nat.cast_ofNat] at hh
    omega
  have h₄ : (m:ℝ)+1 ≤ -(2:ℝ)^k ∨ (2:ℝ)^k ≤ m := by exact_mod_cast h₃
  rw [hs]
  push_cast
  simp only [pow_succ] at h₁ h₂ ⊢
  refine ⟨by linarith only [h₁],by linarith only [h₂],?_⟩
  rcases h₄ with h₄|h₄
  · exact .inl (by linarith only [h₄])
  · exact .inr (by linarith only [h₄])

end
end KPZ.Matching
