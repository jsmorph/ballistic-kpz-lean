module

public import KPZ.ReferenceCompact.Piece
public import KPZ.ReferenceSpatial.Theorem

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

structure Tracked (τ : Time) (x y R : ℝ) (n : ℕ) (z : Environment) (f : Track) : Prop where
  optimal : Optimal z f (site x n) (↑(half τ.val n)+site y n) (2*half τ.val n)
  bounded : ∀ a : ℤ, 0 ≤ a → a ≤ (half τ.val n:ℤ) → |(vertexAt f a:ℝ)/(n:ℝ)^2| ≤ R

theorem track_bound (h : Optimal z f i j (2*m))
    (ht : ∀ r : ℕ, r < 2*m → ((r:ℤ),f (r+1)) ∈ ReferenceSpatial.band k l B)
    (hk : k ≤ i) (hl : i ≤ l) (hB : 0 ≤ B) (ha : 0 ≤ a₀) (hb : a₀ ≤ (m:ℤ)) :
    2*(k:ℝ)-B ≤ 2*(vertexAt f a₀:ℝ) ∧ 2*(vertexAt f a₀:ℝ) ≤ 2*(l:ℝ)+B := by
  rcases ha.eq_or_lt with he|hp
  · subst a₀
    simp only [vertexAt,Int.toNat_zero,mul_zero,h.initial,sub_zero]
    have h₁ : (k:ℝ) ≤ i := by exact_mod_cast hk
    have h₂ : (i:ℝ) ≤ l := by exact_mod_cast hl
    constructor <;> linarith only [h₁,h₂,hB]
  let r := 2*a₀.toNat-1
  have hr : (r:ℤ)+1 = 2*a₀ := by unfold r;omega
  have he : r+1 = 2*a₀.toNat := by unfold r;omega
  have hd : (r:ℝ)+1 = 2*a₀ := by exact_mod_cast hr
  have he' := ht r (by omega)
  simp only [ReferenceSpatial.band,mem_ofPred_eq,he,Int.cast_natCast,hd] at he'
  unfold vertexAt
  rw [Int.cast_sub]
  constructor <;> linarith only [he'.1,he'.2]

theorem corridor (τ : Time) (x y : ℝ) : ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → ∃ R : ℝ,
    ∀ᶠ n in atTop, Except field (C*exp (-u)) (fun z => ∃ f, Tracked τ x y R n z f) := by
  obtain ⟨C,p,hC,_,he⟩ := ReferenceSpatial.diagonal
  let a := min x y
  let b := max x y
  let K := max |a| |b| + 1
  refine ⟨C+C,fun u hu => ?_⟩
  let H := C*u^p*canonicalWidth τ
  have hH : 0 ≤ H := by
    have := canonicalWidth_pos τ
    unfold H
    positivity
  have ha : -K < a := by unfold K;linarith only [neg_le_abs a,le_max_left |a| |b|]
  have hb : b < K := by unfold K;linarith only [le_abs_self b,le_max_right |a| |b|]
  refine ⟨K+H,?_⟩
  filter_upwards [he τ u hu,sites_fit τ a b 0,eventually_gt_atTop 0,
    (site_limit a).eventually (lt_mem_nhds ha),(site_limit b).eventually (gt_mem_nhds hb)]
    with n hn hr h₀ hl hd
  rw [add_zero,sub_zero] at hr
  rw [add_mul]
  refine ((hn (site a n)).and (hn (site b n))).imp fun z hz => ?_
  have hk := site_mono n (min_le_left x y)
  have hi := site_mono n (le_max_left x y)
  obtain ⟨f,hf,ht⟩ := stay hz.1 hz.2 hk hi (site_mono n (min_le_right x y))
    (site_mono n (le_max_right x y)) hr
  refine ⟨f,hf,fun i hi' hi'' => ?_⟩
  have hu' : 0 ≤ H*(n:ℝ)^2 := by positivity
  have he' := track_bound hf ht hk hi hu' hi' hi''
  have hs : 0 < (n:ℝ)^2 := by positivity
  rw [abs_le,le_div_iff₀ hs,div_le_iff₀ hs]
  have hl' := (lt_div_iff₀ hs).mp hl
  have hd' := (div_lt_iff₀ hs).mp hd
  change 2*(site a n:ℝ)-H*n^2 ≤ _ ∧ _ ≤ 2*(site b n:ℝ)+H*n^2 at he'
  constructor <;> linarith only [he'.1,he'.2,hd',hl',hu']

end
end KPZ.ReferenceCompact
