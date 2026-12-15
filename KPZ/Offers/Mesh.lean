module

public import KPZ.Offers.Times

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

structure Mesh (N : ℝ≥0) (l : ℝ) (G : Finset ℝ≥0) : Prop where
  margin : ∀ a ∈ G, l ≤ a ∧ (a:ℝ)+l ≤ N
  cover : ∀ d ∈ Icc (0:ℝ) N,
    ∃ a ∈ G, ((a:ℝ)-l = 0 ∨ (a:ℝ)-l < d) ∧ d ≤ (a:ℝ)+l

variable {l : ℝ} {G : Finset ℝ≥0}

theorem mesh (hl : 0 < l) (hN : 2*l ≤ N) :
    ∃ b : ℝ, l ≤ b ∧ b ≤ 2*l ∧ ∃ G : Finset ℝ≥0,
      (G.card:ℝ) ≤ (N:ℝ)/l ∧ Mesh N b G := by
  let k := ⌊(N:ℝ)/l⌋₊
  have hk : 2 ≤ k := Nat.le_floor (by rw [Nat.cast_ofNat,le_div_iff₀ hl]; exact hN)
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk₀ := zero_lt_one.trans_le hk'
  let b := (N:ℝ)/k
  have h₁ : l ≤ b := by
    have h := Nat.floor_le (show 0 ≤ (N:ℝ)/l by positivity)
    rw [le_div_iff₀ hl] at h
    exact (le_div_iff₀ hk₀).mpr ((mul_comm ..).trans_le h)
  have h₂ : b ≤ 2*l := by
    have h₃ : (N:ℝ)/l ≤ 2*k := (Nat.lt_floor_add_one _).le.trans (by linarith only [hk'])
    rw [div_le_iff₀ hl] at h₃
    exact (div_le_iff₀ hk₀).mpr (by linarith only [h₃])
  have hb := hl.trans_le h₁
  have he : (k:ℝ)*b = N := mul_div_cancel₀ _ hk₀.ne'
  let f := fun j : ℕ => Real.toNNReal (((j:ℝ)+1)*b)
  have hf (j : ℕ) : (f j:ℝ) = ((j:ℝ)+1)*b := Real.coe_toNNReal _ (by positivity)
  refine ⟨b,h₁,h₂,(Finset.range (k-1)).image f,?_,?_,?_⟩
  · apply le_trans _ (Nat.floor_le (show 0 ≤ (N:ℝ)/l by positivity))
    apply Nat.cast_le.mpr
    exact Finset.card_image_le.trans ((Finset.card_range _).trans_le (Nat.sub_le _ _))
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    have hj' : (j:ℝ)+2 ≤ k := by
      rw [Finset.mem_range] at hj
      exact_mod_cast (show j+2 ≤ k by omega)
    rw [hf]
    constructor
    · exact le_mul_of_one_le_left hb.le (by simp)
    linarith only [he,mul_le_mul_of_nonneg_right hj' hb.le]
  intro d hd
  let j := min (⌈d/b⌉₊-1) (k-2)
  have hj : j < k-1 := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hu : ⌈d/b⌉₊ ≤ k := Nat.ceil_le.mpr ((div_le_iff₀ hb).mpr (hd.2.trans_eq he.symm))
  refine ⟨f j,Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj),?_⟩
  rw [hf]
  constructor
  · by_cases hj' : j = 0
    · exact Or.inl (by simp [hj'])
    right
    have hx : j < ⌈d/b⌉₊ := by unfold j at *; omega
    have hv := (lt_div_iff₀ hb).mp (Nat.lt_ceil.mp hx)
    linarith only [hv]
  have hx : ⌈d/b⌉₊ ≤ j+2 := by unfold j; omega
  have hv : d/b ≤ (j:ℝ)+2 := (Nat.le_ceil _).trans (by exact_mod_cast hx)
  linarith only [(div_le_iff₀ hb).mp hv]

theorem Mesh.interval (h : Mesh N l G) (hl : 0 < l)
    (hb : 0 ≤ u) (hb' : u+v ≤ N) (hv : 4*l ≤ v) :
    ∃ a ∈ G, u ≤ (a:ℝ)-l ∧ (a:ℝ)+l ≤ u+v := by
  obtain ⟨a,ha,h₁,h₂⟩ := h.cover (u+2*l) ⟨by linarith,by linarith⟩
  exact ⟨a,ha,by linarith only [h₂],by rcases h₁ with h|h <;> linarith⟩

end
end KPZ.Offers
