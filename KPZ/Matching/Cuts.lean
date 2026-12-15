module

public import KPZ.Response.GeometryOriginal

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open Intervals

namespace RandomCuts

variable {S : Set ℝ} {N : ℝ≥0} {a b c : Center → ℝ}

theorem measurable_subcut (ha : Measurable a) (hb : Measurable b) (m j : ℕ) :
    Measurable fun u => Range.cut (duration (a u) (b u)) m j + a u := by
  unfold Range.cut duration
  fun_prop

def sourceSet (S : Set ℝ) (N : ℝ≥0) (c : Center) := insert (-c.2) (insert ((N:ℝ)-c.2) S)

theorem family (N : ℝ≥0) (hS : S.Countable) (n : ℕ) :
    ∃ F : Set (Center → ℝ), F.Countable ∧ (∀ a ∈ F, Measurable a) ∧
      ∀ c t, t ∈ cutLevels (sourceSet S N c) n → ∃ a ∈ F, a c = t := by
  induction n with
  | zero =>
    let a : Center → ℝ := fun c => -c.2
    let b : Center → ℝ := fun c => N-c.2
    refine ⟨insert a (insert b ((fun x _ => x) '' S)),
      ((hS.image _).insert _).insert _,?_,?_⟩
    · rintro f (rfl|rfl|⟨_,_,rfl⟩)
      · exact measurable_snd.neg
      · exact measurable_const.sub measurable_snd
      · exact measurable_const
    · rintro c t (rfl|rfl|h)
      · exact ⟨a,Or.inl rfl,rfl⟩
      · exact ⟨b,Or.inr (Or.inl rfl),rfl⟩
      · exact ⟨fun _ => t,Or.inr (Or.inr ⟨t,h,rfl⟩),rfl⟩
  | succ n ih =>
    obtain ⟨F,hF,hf,h⟩ := ih
    let gen (a b : Center → ℝ) (p : ℕ × ℕ) (c : Center) :=
      Range.cut (duration (a c) (b c)) p.1 p.2 + a c
    refine ⟨F ∪ ⋃ a ∈ F, ⋃ b ∈ F, Set.range (gen a b),
      hF.union (hF.biUnion fun _ _ => hF.biUnion fun _ _ => Set.countable_range _),?_,?_⟩
    · rintro g (hg|hg)
      · exact hf _ hg
      obtain ⟨a,ha,hg⟩ := Set.mem_iUnion₂.mp hg
      obtain ⟨b,hb,p,rfl⟩ := Set.mem_iUnion₂.mp hg
      exact measurable_subcut (hf _ ha) (hf _ hb) p.1 p.2
    · intro u t ht
      rw [cutLevels] at ht
      rcases ht with ht|ht
      · obtain ⟨g,hg,hu⟩ := h u t ht
        exact ⟨g,Or.inl hg,hu⟩
      obtain ⟨x,hx,ht⟩ := Set.mem_iUnion₂.mp ht
      obtain ⟨y,hy,p,rfl⟩ := Set.mem_iUnion₂.mp ht
      obtain ⟨a,ha,rfl⟩ := h u x hx
      obtain ⟨b,hb,rfl⟩ := h u y hy
      exact ⟨gen a b p,Or.inr (Set.mem_iUnion₂.mpr
        ⟨a,ha,Set.mem_iUnion₂.mpr ⟨b,hb,⟨p,rfl⟩⟩⟩),rfl⟩

theorem cover (N : ℝ≥0) (hS : S.Countable) :
    ∃ F : Set (Center → ℝ), F.Countable ∧ (∀ a ∈ F, Measurable a) ∧
      ∀ c t, t ∈ horizons S c N → ∃ a ∈ F, a c = t := by
  choose F hF hf h using family N hS
  refine ⟨⋃ n,F n,Set.countable_iUnion hF,fun a ha => ?_,fun c t ht => ?_⟩
  · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ha
    exact hf n a hn
  · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ht
    obtain ⟨a,ha,he⟩ := h n c t hn
    exact ⟨a,Set.mem_iUnion.mpr ⟨n,ha⟩,he⟩

end RandomCuts

end
end KPZ.Matching
