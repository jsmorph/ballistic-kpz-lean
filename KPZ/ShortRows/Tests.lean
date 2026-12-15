module

public import KPZ.ShortRows.Slab

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Comparison.Endpoint Comparison.Shape Comparison.Motion
open Response Response.Coordinates Response.Coordinates.Band Response.Coordinates.Annulus

variable {p B C E m R D Y : ℝ} {s r t : ℝ≥0} {i j : ℤ}
variable {u v a b : ℝ} {S : Set ℝ} {y : Input} {Z : Zone}

variable {A : Layout} {z : Input}

theorem Prices.transfer (he : Set.EqOn y z Z.tiles) (h : Prices Z s D B E y) :
    Prices Z s D B E z := by
  have hg {a b : ℝ} (hu : Z.u ≤ a) (hv : b ≤ Z.v) :
      read z a b = read y a b :=
    funext fun _ => local_read fun _ hm hn _ _ =>
      (he ⟨(Int.floor_mono hu).trans hm,hn.trans_le (Int.ceil_mono hv)⟩).symm
  constructor
  · intro a b ha hb hu hab hv m hm hl i j w hd hw hj
    rw [hg hu hv] at hw
    exact h.1 ha hb hu hab hv hm hl hd hw hj
  · intro a b ht h₁ h₂ i j hd hm
    rw [hg ht.start ht.stop]
    exact h.2 ht h₁ h₂ hd hm

def Estimates (D B C p : ℝ) (s : ℝ≥0) :=
  ∀ (Z : Zone) (Y : ℝ), Z.S.Countable → s ≤ Z.n → Z.v-Z.u ≤ Z.n →
    log (2+(Z.n:ℝ)/s) ≤ Y → 1 ≤ Y → C*Y ≤ s →
    Except law (C*exp (-Y)) (fun y => Sampled Z.S y → Prices Z s D B (C*Y^p*beta s) y)

theorem estimates (hD : 1 ≤ D) (hB : 1 ≤ B) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ᶠ s : ℝ≥0 in atTop, Estimates D B C p s :=
  priced hD hB

theorem Estimates.test (h : Estimates (A.D+1) B C p A.s)
    (hS : S.Countable) (hs : ∀ᵐ y ∂law, Sampled S y)
    (hl : log (2+(A.r:ℝ)/A.s) ≤ Y) (hY : 1 ≤ Y) (ht : C*Y ≤ A.s) :
    ∃ G : Set Input, MeasurableSet G ∧ Depends A.rows G ∧ law.real Gᶜ ≤ C*exp (-Y) ∧
      ∀ y ∈ G, A.OnRow S B (C*Y^p*beta A.s) y := by
  let V := {y | A.OnRow S B (C*Y^p*beta A.s) y}
  have hd : Depends A.rows V :=
    fun _ _ he => ⟨Prices.transfer (Z := A.zone S) he, Prices.transfer (Z := A.zone S) he.symm⟩
  obtain ⟨G,hg,hm,hG,he⟩ := hd.compl.cover
  refine ⟨Gᶜ,hm.compl,hG.compl,?_,fun _ hu => by_contra fun hf => hu (hg hf)⟩
  rw [compl_compl,Measure.real,he]
  have hh := h (A.zone S) Y hS A.s_le A.slab_length hl hY ht
  exact hh.eventually (Q := fun y => y ∈ V) (hs.mono fun _ hs h₁ => h₁ hs)

end
end KPZ.ShortRows
