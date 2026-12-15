module

public import KPZ.Response.AnnulusMoment

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

open scoped ENNReal

/-- Parameters fixed before the time horizon and the objectives are chosen. -/
structure Constants (g : Ratio) (b : ℕ) (η : ℝ) where
  C : ℝ
  p : ℝ
  H : ℝ
  M : ℝ
  Y : ℝ
  Q : ℝ
  ξ : ℝ
  V : ℝ≥0∞
  start : ℝ≥0
  power : 1 ≤ p
  error : 1 ≤ H
  threshold : 1 ≤ Y
  price : 4 ≤ Q
  finite : V ≠ ∞
  hop : g.Hop C p H
  localize : ∀ t, start ≤ t → g.Detects C p H Y M Q t
  counts : ∀ t, start ≤ t → Coarse.Estimate (frames Q t) 1 2 ξ (Q*beta t) V
  frequency : ∀ {m : ℕ} {S : Set ℝ} {r : ℕ → ℝ≥0},
    S.Countable → Schedule g r → ∀ (i x : ℤ) (T : Fin m → Set Input),
      (∀ j, Coarse.Test (frame Q (r (target j)) i x) (T j) ξ) →
      law.real (Frequent b (g.good S r i x C p Y T))ᶜ ≤ 2*exp (-η*m)

theorem constants (g : Ratio) {b : ℕ} (hb : 0 < b) {η : ℝ} (hl : 0 < η) :
    Nonempty (Constants g b η) := by
  obtain ⟨C,p,hC,hp,h⟩ := g.comparisons
  obtain ⟨H,hH,hh⟩ := g.hop hC hp
  obtain ⟨Y,ξ,hY,hξ,hξ',hf⟩ := Ratio.frequency h hC hp b hb hl
  obtain ⟨M,Q,_,hQ,hd⟩ := g.corridor hC hp hY (g.radius_ge hH hY hp)
  obtain ⟨V,hV,hv⟩ := Coarse.coarse_moment 1 2 (by linarith : 1 ≤ Q) hξ hξ'
  obtain ⟨t,ht⟩ := eventually_atTop.mp (hd.and hv)
  exact ⟨C,p,H,M,Y,Q,ξ,V,t,hp,hH,hY,hQ,hV,hh,fun r hr => (ht r hr).1,
    fun r hr => (ht r hr).2 _ (frames_uniform Q r),
    fun {_ _ _} hS hr i x T => hf hS hr i x Q T⟩

variable {g : Ratio} {b m : ℕ} {η : ℝ} {r : ℕ → ℝ≥0} {N : ℝ≥0}

namespace Constants

variable (d : Constants g b η)

def testAt (S : Set ℝ) (r : ℕ → ℝ≥0) (T : Fin m → Tile → Set Input)
    (z : Tile) (j : Fin m) :=
  g.good S r z.1 z.2 d.C d.p d.Y (fun k => T k z) j

def pass (S : Set ℝ) (r : ℕ → ℝ≥0) (T : Fin m → Tile → Set Input)
    (J P : Prizes) (N : ℝ≥0) (j : Fin m) :=
  Coarse.screened (frames d.Q (r (target j))) S (d.Q*beta (r (target j)))
    (objective J N) (objective P N) (T j)

structure Tests (r : ℕ → ℝ≥0) (S : Set ℝ) (T : Fin m → Tile → Set Input) : Prop where
  valid : ∀ j z, Coarse.Test (frames d.Q (r (target j)) z) (T j z) d.ξ
  bound : ∀ j (s : Finset Tile), Coarse.Packed s (frames d.Q (r (target j))) 1 →
    ∀ (N : ℝ) (J P : Coarse.Problem N) (U : Set Input),
      Coarse.Data (frames d.Q (r (target j))) (Band.cuts S) s J P U →
      Coarse.moment s U (Coarse.screened (frames d.Q (r (target j))) (Band.cuts S)
        (d.Q*beta (r (target j))) J P (T j)) 2 ≤ d.V * law U

theorem tests (m : ℕ) (hr : Schedule g r) (h₀ : d.start ≤ r 0) :
    ∃ S₀ : Set ℝ, S₀.Countable ∧ ∀ S, S₀ ⊆ S → S.Countable →
      ∃ T : Fin m → Tile → Set Input, d.Tests r S T := by
  choose A ha hh using fun j : Fin m => d.counts (r (target j))
    (h₀.trans (hr.mono (Nat.zero_le _)))
  refine ⟨⋃ j, A j,Set.countable_iUnion ha,?_⟩
  intro S hS hs
  choose T ht hb using fun j => hh j S ((Set.subset_iUnion A j).trans hS) hs
  exact ⟨T,ht,hb⟩

end Constants

end Annulus

end Coordinates

end Response

end
end KPZ
