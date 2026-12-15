module

public import KPZ.ReferenceCompact.Short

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

def edge (n : ℕ) (a : ℝ) := (⌊a/step n⌋:ℝ)*step n

theorem tick_edge (n : ℕ) (a : ℝ) : Tick n (edge n a) := ⟨_,rfl⟩

theorem Tick.refine (h : Tick n a) : Tick (n+1) a := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i*8,by rw [Int.cast_mul,Int.cast_ofNat,mul_assoc,step_succ]⟩

theorem edge_le (n : ℕ) (a : ℝ) : edge n a ≤ a :=
  (le_div_iff₀ (step_pos n)).mp (Int.floor_le _)

theorem le_edge (n : ℕ) (a : ℝ) : a-step n ≤ edge n a := by
  have ht := (div_lt_iff₀ (step_pos n)).mp (Int.lt_floor_add_one (a/step n))
  unfold edge
  linarith only [ht]

theorem Tick.le_edge_of_le (h : Tick n b) (hl : b ≤ a) : b ≤ edge n a := by
  obtain ⟨i,rfl⟩ := h
  have hi := Int.le_floor.mpr ((le_div_iff₀ (step_pos n)).mpr hl)
  unfold edge
  exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr hi) (step_pos _).le

theorem edge_limit (a : ℝ) : Tendsto (fun n => edge n a) atTop (𝓝 a) := by
  have hl := (tendsto_const_nhds (x := a)).sub step_limit
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => le_edge n a) (fun n => edge_le n a)

theorem pad_sequence {f : ℕ → ℝ} (he : ∀ i, 0 ≤ e i) (hs : Summable e)
    (hf : Tendsto f atTop (𝓝 a)) (h : ∀ i ≥ n, f (i+1) ≤ f i + e (i+1)) :
    a ≤ f n + ∑' i, e i := by
  refine le_of_tendsto hf ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  apply le_trans (b := f n + ∑ i ∈ Finset.range (m+1), e i) _
    (add_le_add le_rfl (hs.sum_le_tsum _ fun i _ => he i))
  induction m,hm using Nat.le_induction with
  | base => exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => he i)
  | succ m hm ih =>
    rw [Finset.sum_range_succ,← add_assoc]
    exact (h m hm).trans (add_le_add ih le_rfl)

theorem pad_left (hf : Superadditive F) (he : ∀ i, 0 ≤ e i) (hs : Summable e)
    (hh : ∀ i ≥ n, Small K (e i) i F) (ha : -K+1 ≤ a) (hb : a ≤ K)
    (ht : a < b) (hx : |x| ≤ K) (y : ℝ) :
    fieldAt F a b ht x y ≤
      fieldAt F (edge n a) b ((edge_le _ _).trans_lt ht) x y + ∑' i, e i := by
  have hu (i : ℕ) := (edge_le i a).trans_lt ht
  have hl := field_limit F ht hu (edge_limit a) tendsto_const_nhds
    (tendsto_const_nhds (x := x)) (tendsto_const_nhds (x := y))
  apply pad_sequence he hs hl
  intro i hi
  have hi' := (tick_edge i a).refine.le_edge_of_le (edge_le i a)
  rcases hi'.eq_or_lt with hi'|hi'
  · simp only [hi']
    exact le_add_of_nonneg_right (he _)
  have hs' := hh (i+1) (by omega) (edge i a) (edge (i+1) a)
    (by linarith only [ha,le_edge i a,step_le i]) ((edge_le _ _).trans hb)
    (tick_edge _ _).refine (tick_edge _ _) hi'
    (by linarith only [step_succ i,le_edge i a,edge_le (i+1) a]) x hx
  have hg := hf _ _ _ hi' (hu (i+1)) x x y
  linarith only [hs'.1,hg]

end
end KPZ.ReferenceCompact
