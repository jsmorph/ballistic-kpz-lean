module

public import KPZ.ReferenceCompact.MeshScale

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}
variable {a₀ a₁ b₀ b₁ i₀ i₁ j₀ j₁ : ℤ}
open Interpolation
variable {v₀ v₁ : Vertex}
open KPZDirectedLandscape
open scoped Intrinsic
open Intrinsic (Passage)
open KPZDirectedLandscape.FieldProbability
variable {Q : FieldLaw} {L : Set R4up} {δ ε : ℝ} {κ : ℕ → ℕ} {F : Passage}
variable {ι : Type*} {ℓ : Filter ι} {N : ι → ℕ} {Z : ι → Environment}
  {qx : R4up} {V : ι → Vertex} {t₀ t₁ t₂ : ℝ}
variable {γ : ProbabilityMeasure Draw}
open Geodesics
open Profiles (Time)
open Drift (canonicalWidth canonicalWidth_pos)
variable {τ : Time} {f : Track} {g : ℝ → ℝ} {s₁ s₂ : ℝ}
open Drift (canonicalHeight canonicalHeight_pos canonicalWidth_sq canonicalHeight_cube QuadraticShape)
open Profiles (ShapeAt)
open Drift (squareCost squareCost_apply)
variable {e : ℕ → ℝ} {N₀ : ℕ}

def Tick (n : ℕ) (u : ℝ) := ∃ i : ℤ, u = i*step n

theorem Tick.separated (ha : Tick n a) (hb : Tick n b) (h : a < b) : step n ≤ b-a := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  have hi : i < j := by exact_mod_cast (mul_lt_mul_iff_left₀ (step_pos n)).mp h
  have hh : 1 ≤ (j:ℝ)-i := by exact_mod_cast (show 1 ≤ j-i by omega)
  rw [← sub_mul]
  exact le_mul_of_one_le_left (step_pos n).le hh

theorem Tick.negate (ha : Tick n a) : Tick n (-a) := by
  obtain ⟨i,rfl⟩ := ha
  exact ⟨-i,by rw [Int.cast_neg,neg_mul]⟩

def chunk (K n : ℕ) : Finset ℤ :=
  Finset.Icc (-((K:ℤ)*8^n)) ((K:ℤ)*8^n)

theorem chunk_card (K n : ℕ) : ((chunk K n).card:ℝ) ≤ (2*K+1)*(8:ℝ)^n := by
  have hs : (K:ℤ)*8^n ≥ 0 := by positivity
  have hi := Int.card_Icc_of_le (-((K:ℤ)*8^n)) ((K:ℤ)*8^n) (by omega)
  have he : ((chunk K n).card:ℝ) = (K:ℝ)*8^n+1- -(K*8^n) := by
    unfold chunk
    exact_mod_cast hi
  rw [he]
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8) (n := n)]

theorem Tick.index {K : ℕ} (ha : Tick n a) (hl : -(K:ℝ) ≤ a) (hu : a ≤ K) :
    ∃ i ∈ chunk K n, a = i*step n := by
  obtain ⟨i,rfl⟩ := ha
  refine ⟨i,?_,rfl⟩
  rw [step,div_pow,one_pow,← div_eq_mul_one_div,le_div_iff₀ (by positivity),neg_mul] at hl
  rw [step,div_pow,one_pow,← div_eq_mul_one_div,div_le_iff₀ (by positivity)] at hu
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

def Short (K A : ℝ) (n : ℕ) (s t : ℝ) (F : Passage) : Prop :=
  ∀ h : s < t, t-s ≤ 8*step n → ∀ x : ℝ, |x| ≤ K →
    -A ≤ fieldAt F s t h x x ∧ ∀ y : ℝ,
      fieldAt F s t h x y ≤ A - (y-x)^2/(16*step n)

theorem short_of_shape (hk : 0 ≤ K) (hc : 1 ≤ C) (hp : 1 ≤ p) (ht : a < b)
    (hl : step n ≤ b-a) (hu : b-a ≤ 8*step n)
    (hs : ShapeAt canonicalHeight canonicalWidth squareCost (1/2) C p ⟨b-a,sub_pos.mpr ht⟩
      0 (100*((n:ℝ)+1)) (shiftField 0 a F)) :
    Short K (cost K C p n) n a b F := by
  let τ : Time := ⟨b-a,sub_pos.mpr ht⟩
  change ShapeAt canonicalHeight canonicalWidth squareCost (1/2) C p τ
    0 (100*((n:ℝ)+1)) (shiftField 0 a F) at hs
  have ht' : 0 < τ.val := τ.property
  have h₀ : τ.val+a = b := sub_add_cancel _ _
  intro h _ x hx
  have he := term_le_cost (τ := τ) hk hc hp hl hu hx
  have h₁ (y : ℝ) : |fieldAt F a b h x y + (y-x)^2/τ.val| ≤
      (1/2)*((y-x)^2/τ.val) + cost K C p n := by
    have hh := hs x y x (Or.inl rfl)
    simp only [sub_zero,squareCost_apply,
      show τ.val*((y-x)/τ.val)^2 = (y-x)^2/τ.val by field_simp] at hh
    simp only [fieldAt,shiftField,ContinuousMap.comp_apply,ContinuousMap.coe_mk,add_zero,
      zero_add,h₀] at hh
    exact hh.trans (add_le_add le_rfl he)
  constructor
  · simpa using (abs_le.mp (h₁ x)).1
  intro y
  have ht₂ : (y-x)^2/(16*step n) ≤ (y-x)^2/(τ.val*2) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by change (b-a)*2 ≤ _;linarith only [hu])
  rw [← div_div _ τ.val] at ht₂
  linarith only [(abs_le.mp (h₁ y)).2,ht₂]

end
end KPZ.ReferenceCompact
