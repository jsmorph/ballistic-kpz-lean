module

public import KPZ.Response.NestPadded
public import KPZ.Response.HorizonTheorem

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse
open scoped ENNReal Classical

open Shell
open KPZ.Response.Trials

def distance {M : ℕ} (l : Fin M → ℕ) (j : ℕ) (i : Fin M) := (j:ℤ) - (l i:ℤ)

structure Rows {M : ℕ} (l : Fin M → ℕ) (d : ComparisonData)
    (S : Set ℝ) (k : ℝ) (c : Center) (W : Fin M → Set Tile)
    (U : ℕ → Fin M → Set Pair) : Prop where
  measurable : ∀ j i, MeasurableSet (U j i)
  scope : ∀ j i, Local (padded c.2 j) (fun p => p ∈ U j i)
  small : ∀ j i, freshLaw.real (U j i) ≤ share (distance l j i) / fee k (distance l j i)
  pass : ∀ j i, ∀ p ∉ U j i,
    recenter c p.1 ∈ single S d.ε d.C d.p d.Z j (l i) ∧
    recenter c (fill (W i) p.1 p.2) ∈ single S d.ε d.C d.p d.Z j (l i)

theorem rows {ε k : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hk : 0 < k) :
    ∃ d : ComparisonData, d.ε = ε ∧ ∀ {M : ℕ} (l : Fin M → ℕ)
      {S : Set ℝ}, S.Countable → ∀ (c : Center) (W : Fin M → Set Tile),
        ∃ U, Rows l d S k c W U := by
  obtain ⟨C,p,hC,hp,h⟩ := Annulus.Zone.controls he he'
  obtain ⟨Z,hZ,hz⟩ := confidence hC hk
  obtain ⟨b,η,hb,hη,hβ⟩ := Fields.beta_growth
  let d : ComparisonData :=
    ⟨ε,C,p,Z,b,η/4,he,he',hC,hp,hZ,hb,by positivity,fun s t hs ht => by
      rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
      exact hβ s t hs ht⟩
  refine ⟨d,rfl,?_⟩
  intro M l S hs c W
  let V := single S ε C p Z
  have hh (j : ℕ) (i : Fin M) :
      ∃ U : Set Pair, MeasurableSet U ∧ Local (padded c.2 j) (fun p => p ∈ U) ∧
        freshLaw.real U ≤ share (distance l j i) / fee k (distance l j i) ∧
        ∀ p ∉ U, recenter c p.1 ∈ V j (l i) ∧
          recenter c (fill (W i) p.1 p.2) ∈ V j (l i) := by
    have hV : Depends (region j) (V j (l i)) := single_local _ _
    obtain ⟨A,ha,hm,hd,hμ⟩ := hV.compl.cover
    obtain ⟨U,hu,hl,hr,hu'⟩ := padded_test hd hm c (W i)
    refine ⟨U,hu,hl,hr.trans ?_,?_⟩
    · rw [Measure.real_def,hμ]
      have hw := hz j (l i) 0 (Nat.zero_le _)
      rw [pow_zero,one_mul] at hw
      exact (mul_le_mul_of_nonneg_left (single_bound hs hZ h j (l i)) (by norm_num)).trans hw
    intro p hp
    exact ⟨by_contra fun ht => (hu' p hp).1 (ha ht),by_contra fun ht => (hu' p hp).2 (ha ht)⟩
  choose U hm hl hr hu using hh
  exact ⟨U,hm,hl,hr,hu⟩

end Nest

end Coordinates

end Response

end
end KPZ
