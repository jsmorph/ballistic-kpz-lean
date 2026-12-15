module

public import KPZ.ReferenceCompact.Fixed
public import KPZ.Reference.Coercivity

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

structure Controls (F : Passage) (K M c : ℝ) : Prop where
  positive : 0 < c
  size : 0 ≤ M
  first : ∀ s t : ℝ, -K ≤ s → ∀ h : s < t, t ≤ K → ∀ x y : ℝ, |x| ≤ K →
    fieldAt F s t h x y ≤ M-c*(y-x)^2
  last : ∀ s t : ℝ, -K ≤ s → ∀ h : s < t, t ≤ K → ∀ x y : ℝ, |y| ≤ K →
    fieldAt F s t h x y ≤ M

def Bounds (F : Passage) := ∀ K : ℝ, 0 ≤ K → ∃ M c, Controls F K M c

theorem Joint.bounds (h : Joint κ Q γ) (hc : Converges κ Q) :
    ∀ᵐ F ∂(Q : Measure Passage), Bounds F := by
  have h₂ : CompactSecond Q := fun L hL => hc.moments L hL 2 (by norm_num)
  have hi (K : ℕ) := interval_estimate h.invariants h₂ h.super h.shape K (by positivity)
  have hh := ae_all_iff.mpr hi
  filter_upwards [hh,h.reversal.quasiMeasurePreserving.ae hh] with F hf hr K _
  let n := ⌈K⌉₊
  have hn : K ≤ n := Nat.le_ceil _
  obtain ⟨c,hc,A,ha⟩ := hf n
  obtain ⟨d,hd,B,hb⟩ := hr n
  refine ⟨max 0 (max A B),c,hc,le_max_left _ _,?_,?_⟩
  · intro s t hs h ht x y hx
    apply (ha _ _ ((neg_le_neg hn).trans hs) h (ht.trans hn) _ _ (hx.trans hn)).trans
    exact sub_le_sub_right ((le_max_left A B).trans (le_max_right _ _)) _
  intro s t hs h ht x y hy
  have he := hb (-t) (-s) (neg_le_neg (ht.trans hn)) (neg_lt_neg h)
    (by linarith only [hs,hn]) y x (hy.trans hn)
  simp only [Laws.reverseField,Laws.invert,fieldAt,ContinuousMap.comp_apply,
    ContinuousMap.coe_mk,neg_neg] at he
  exact he.trans ((sub_le_self _ (by positivity)).trans
    ((le_max_right A B).trans (le_max_right _ _)))

structure Fits (F : Passage) (s t x y K : ℝ) : Prop where
  forward : s < t
  left : -K ≤ s
  right : t ≤ K
  initial : |x| ≤ K
  terminal : |y| ≤ K
  lower : -K ≤ fieldAt F s t forward x y

theorem Chain.location (h : Chain F s₁ s₂ x y g) (hb : Fits F s₁ s₂ x y K)
    (he : Controls F K M c) (hu : u ∈ Icc s₁ s₂) :
    |g u| ≤ K + √((2*M+K)/c) := by
  have ha := Real.sqrt_nonneg ((2*M+K)/c)
  rcases hu.1.eq_or_lt with hu₁|hu₁
  · rw [← hu₁,h.start]
    linarith only [hb.initial,ha]
  rcases hu.2.eq_or_lt with hu₂|hu₂
  · rw [hu₂,h.finish]
    linarith only [hb.terminal,ha]
  have h₁ := he.first _ _ hb.left hu₁ (hu.2.trans hb.right) _ (g u) hb.initial
  have h₂ := he.last _ _ (hb.left.trans hu.1) hu₂ hb.right (g u) _ hb.terminal
  have h₃ := h.cut hu₁ hu₂
  have h₄ : (g u-x)^2 ≤ (2*M+K)/c := by
    rw [le_div_iff₀ he.positive]
    linarith only [h₁,h₂,h₃,hb.lower]
  linarith only [Real.abs_le_sqrt h₄,hb.initial,abs_sub_abs_le_abs_sub (g u) x]

theorem Chain.lower (h : Chain F s₁ s₂ x y g) (hb : Fits F s₁ s₂ x y K)
    (he : Controls F K M c) (hu : s₁ ≤ u) (huv : u < v) (hv : v ≤ s₂) :
    -K-2*M ≤ fieldAt F u v huv (g u) (g v) := by
  have ht := huv.trans_le hv
  have ha : -K-M ≤ fieldAt F u s₂ ht (g u) y := by
    rcases hu.eq_or_lt with h₁|h₁
    · subst u
      rw [h.start]
      exact (sub_le_self _ he.size).trans hb.lower
    have h₂ := he.first _ _ hb.left h₁ (ht.le.trans hb.right) _ (g u) hb.initial
    have h₃ : 0 ≤ c*(g u-x)^2 := mul_nonneg he.positive.le (sq_nonneg _)
    linarith only [h₂,h₃,h.cut h₁ ht,hb.lower]
  rcases hv.eq_or_lt with h₁|h₁
  · subst v
    rw [h.finish]
    linarith only [he.size,ha]
  have h₂ := he.last _ _ ((hb.left.trans hu).trans huv.le) h₁ hb.right (g v) _ hb.terminal
  have h₃ := h.chain _ _ _ hu huv h₁ le_rfl
  rw [h.finish] at h₃
  linarith only [h₂,h₃,ha]

end
end KPZ.ReferenceCompact
