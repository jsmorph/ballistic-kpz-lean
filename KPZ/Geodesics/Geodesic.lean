module

public import KPZ.Geodesics.Limit

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

open Real Intrinsic Intervals Calibration Fields
open Comparison Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {W A : ℕ → ℝ} {k l : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T J : ℝ≥0}
  {i j m o : ℤ} {n : ℕ} {ρ : Timeline}
  {K : ℕ} {w α : ℝ}
  {ι : Type*} {l₀ : Filter ι} {X : ι → Model K B R C p r L}
  {a₀ d₀ u₀ v₀ w₀ : ℤ} {Z : ℤ → ℤ}
  {v : ℝ} {Y : Model K B R C p r L}
  {γ : ℝ → ℝ}

structure Geodesic (F : Passage) (s t x y : ℝ) (γ : ℝ → ℝ) : Prop where
  forward : s < t
  start : γ s = x
  finish : γ t = y
  continuous : ContinuousOn γ (Icc s t)
  chain : ∀ a b c : ℝ, s ≤ a → ∀ hab : a < b, ∀ hbc : b < c, c ≤ t →
    fieldAt F a c (hab.trans hbc) (γ a) (γ c) =
      fieldAt F a b hab (γ a) (γ b) + fieldAt F b c hbc (γ b) (γ c)

theorem TraceLimit.score [l₀.NeBot] (hγ : TraceLimit l₀ X s t x y γ)
    (h : Approaches l₀ X F) (hB : 1 ≤ B) (hi : Interior K s t x y)
    (ha : s ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ t) :
    fieldAt F a c (hab.trans hbc) (γ a) (γ c) =
      fieldAt F a b hab (γ a) (γ b) + fieldAt F b c hbc (γ b) (γ c) := by
  let P (u : ℝ) (i : ι) := path (X i) s t x y ((X i).time u)
  have hl (u : ℝ) (hu : u ∈ Icc s t) :
      Tendsto (fun i => (X i).position (P u i)) l₀ (𝓝 (γ u)) := hγ u hu
  have h₁ := hl a ⟨ha,(hab.trans hbc).le.trans hc⟩
  have h₂ := hl b ⟨ha.trans hab.le,hbc.le.trans hc⟩
  have h₃ := hl c ⟨ha.trans (hab.trans hbc).le,hc⟩
  apply tendsto_nhds_unique_of_eventuallyEq (h.score (hab.trans hbc) h₁ h₃)
    ((h.score hab h₁ h₂).add (h.score hbc h₂ h₃))
  filter_upwards [h.optimal hB hi] with i h₀
  exact h₀.score_sum ha hab.le hbc.le hc

theorem TraceLimit.geodesic [l₀.NeBot] (hγ : TraceLimit l₀ X s t x y γ)
    (h : Approaches l₀ X F) (hB : 1 ≤ B) (hC : 1 ≤ C) (hp : 1 ≤ p)
    (hr : 1 ≤ r) (hi : Interior K s t x y) : Geodesic F s t x y γ := by
  obtain ⟨D,α,_,hα,hm⟩ := hγ.modulus h hB hC hp hr hi
  refine ⟨hi.forward,?_,?_,continuous_of_modulus hα hm,fun _ _ _ => hγ.score h hB hi⟩
  · apply tendsto_nhds_unique_of_eventuallyEq (hγ _ (left_mem_Icc.mpr hi.forward.le)) (h.site hB x)
    filter_upwards [h.optimal hB hi] with i h₀
    exact congrArg (X i).position h₀.2.start
  apply tendsto_nhds_unique_of_eventuallyEq (hγ _ (right_mem_Icc.mpr hi.forward.le)) (h.site hB y)
  filter_upwards [h.optimal hB hi] with i h₀
  exact congrArg (X i).position h₀.2.finish

theorem Supported.geodesic (h : Supported B F) (hB : 1 ≤ B) (hst : s < t) (x y : ℝ) :
    ∃ γ, Geodesic F s t x y γ := by
  obtain ⟨K,hi⟩ := (interiors hst x y).exists
  obtain ⟨Y⟩ := h K hi.size
  have ht := Y.tends.mono (Ultrafilter.of_le atTop)
  obtain ⟨γ,hγ⟩ := trace_limit ht hB Y.radius hi
  exact ⟨γ,hγ.geodesic ht hB Y.constant Y.power Y.tail hi⟩

theorem Geodesic.cut (h : Geodesic F s t x y γ) (hs : s < u) (ht : u < t) :
    fieldAt F s t h.forward x y = fieldAt F s u hs x (γ u) + fieldAt F u t ht (γ u) y := by
  simpa only [h.start,h.finish] using h.chain s u t le_rfl hs ht le_rfl

theorem Supported.composition (h : Supported B F) (hB : 1 ≤ B) (hs : s < u) (ht : u < t)
    (x y : ℝ) : IsGreatest (range fun z => fieldAt F s u hs x z + fieldAt F u t ht z y)
      (fieldAt F s t (hs.trans ht) x y) := by
  obtain ⟨γ,hγ⟩ := h.geodesic hB (hs.trans ht) x y
  refine ⟨⟨γ u,(hγ.cut hs ht).symm⟩,?_⟩
  rintro _ ⟨z,rfl⟩
  exact h.superadditive hB _ _ _ hs ht _ _ _

end
end KPZ.Geodesics
