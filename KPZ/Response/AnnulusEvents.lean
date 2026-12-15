module

public import KPZ.Response.AnnulusGrid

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

open scoped Classical ENNReal
open KPZ.Response.Trials

variable {g : Ratio} {b m R : ℕ} {η : ℝ} {d : Constants g b η} {r : ℕ → ℝ≥0}
    {N : ℝ≥0} {A L a : ℝ} {i x : ℤ} {J P : Prizes} {y : Input} {s : Finset Tile}

theorem frequent_nonempty {X : Type} {T : Fin m → Set X} {x : X}
    (hb : 1 < b) (hm : 0 < m) (h : x ∈ Frequent b T) : ∃ j, x ∈ T j := by
  by_contra! he
  have hh : b * total (fun j => (T j)ᶜ) x ≤ m := h
  simp [total,he] at hh
  exact hh.not_gt (lt_mul_of_one_lt_left hm hb)

namespace Grid

variable (I : Grid d r m N)

def typical (z : Tile) := Frequent b (d.testAt I.base r I.T z)

def detected (J P : Prizes) (z : Tile) :=
  ⋃ j, d.pass I.base r I.T J P N j z

theorem pass_measurable (J P : Prizes) (j : Fin m) (z : Tile) :
    MeasurableSet (d.pass I.base r I.T J P N j z) :=
  (Coarse.event_measurable I.base_countable _ _ _ _).inter (I.tests.valid j z).measurable

theorem detected_measurable (J P : Prizes) (z : Tile) :
    MeasurableSet (I.detected J P z) :=
  MeasurableSet.iUnion fun j => I.pass_measurable J P j z

theorem typical_bound (hr : Schedule g r) (z : Tile) :
    law.real (I.typical z)ᶜ ≤ 2*exp (-η*m) :=
  d.frequency I.base_countable hr z.1 z.2 (fun j => I.T j z) (fun j => I.tests.valid j z)

theorem detects (hb : 1 < b) (hm : 0 < m) (hg : Scales g r m A L)
    (hi : (r (3*m+1):ℝ) ≤ i) (ha : (i:ℝ) ≤ a) (ha' : a ≤ i+1) (ht : a ≤ N)
    (hy : Sampled I.base y) (hu : Coarse.Sound (I.enlarged a) y)
    (hG : Global (I.enlarged a) N R A y)
    (hh : y ∈ I.typical (i,x)) (ho : Observed J P N R a x L y) :
    y ∈ I.detected J P (i,x) := by
  obtain ⟨j,hj⟩ := frequent_nonempty hb hm hh
  have hd : g.Detects d.C d.p d.H d.Y d.M d.Q (r (target j)) :=
    d.localize _ (I.large.trans (hg.mono (Nat.zero_le _)))
  exact Set.mem_iUnion.mpr ⟨j,ho.detect hg (I.timing hi ha ha' ht) hy hu hG d.error d.hop
    d.power d.threshold d.price hd (I.ready hg hi (ha.trans ht) x j) hj⟩

def InTime (N : ℝ≥0) (r : ℕ → ℝ≥0) (m : ℕ) (s : Finset Tile) :=
  ∀ z ∈ s, (r (3*m+1):ℝ) ≤ z.1 ∧ (z.1:ℝ) ≤ N

theorem pass_moment (hg : Scales g r m A L) (ht : InTime N r m s)
    (J P : Prizes) (j : Fin m) (U : Set Input) (hU : MeasurableSet U)
    (hu : ∀ z ∈ s, Depends (frames d.Q (r (target j)) z).tilesᶜ U) :
    Coarse.moment s U (d.pass I.base r I.T J P N j) 2 ≤
      (spacing d.Q (r (target j)):ℝ≥0∞)^4 * (d.V * law U) := by
  have hv (J : Prizes) : ∀ᵐ y ∂law, (objective J N).Valid y := by
    filter_upwards [sampled I.countable] with y hy using hy.valid I.first I.last N.coe_nonneg J
  apply moment_packing (fun _ _ => I.pass_measurable J P _ _)
  intro t hs hp
  exact I.tests.bound j t hp N _ _ U
    ⟨fun z hz => I.ready hg (ht z (hs hz)).1 (ht z (hs hz)).2 z.2 j,
      hv J,hv P,hU,fun _ hz => hu _ (hs hz)⟩

theorem detected_moment (hg : Scales g r m A L) (ht : InTime N r m s)
    (J P : Prizes) {F : ℝ} (hf : ∀ j : Fin m, (r (target j):ℝ) ≤ F) :
    Coarse.moment s Set.univ (I.detected J P) 2 ≤
      (m:ℝ≥0∞)^2 * (ENNReal.ofReal ((7+2*d.Q)*F)^4 * d.V) := by
  rw [show (m:ℝ≥0∞) = Fintype.card (Fin m) by simp]
  apply moment_union (F := d.pass I.base r I.T J P N) (fun _ _ => Set.Subset.rfl)
    (fun j z _ => I.pass_measurable J P j z)
  intro j
  have hh := I.pass_moment hg ht J P j Set.univ MeasurableSet.univ (fun _ _ _ _ _ => Iff.rfl)
  rw [measure_univ,mul_one] at hh
  have hQ := d.price
  have h₁ := (spacing_bound (by linarith : 0 ≤ d.Q) (hg.large (target j))).trans
    (mul_le_mul_of_nonneg_left (hf j) (by linarith))
  refine hh.trans (mul_le_mul_left (ENNReal.pow_le_pow_left ?_) _)
  simpa using ENNReal.ofReal_le_ofReal h₁

end Grid

end Annulus

end Coordinates

end Response

end
end KPZ
