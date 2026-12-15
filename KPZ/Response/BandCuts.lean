module

public import KPZ.Response.TimeSplit
public import KPZ.Range.Cuts
public import KPZ.Intervals.Symmetry

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

def cutLevels (S : Set ℝ) : ℕ → Set ℝ
  | 0 => S
  | n+1 => cutLevels S n ∪ ⋃ a ∈ cutLevels S n, ⋃ b ∈ cutLevels S n,
      Set.range (fun p : ℕ × ℕ => Range.cut (duration a b) p.1 p.2 + a)

def cuts (S : Set ℝ) : Set ℝ := ⋃ n, cutLevels S n

variable {S : Set ℝ} {a b c : ℝ} {y : Input}

private theorem levels_mono (S : Set ℝ) : Monotone (cutLevels S) :=
  monotone_nat_of_le_succ fun n => by rw [cutLevels]; exact Set.subset_union_left

theorem subset_cuts (S : Set ℝ) : S ⊆ cuts S :=
  fun _ hx => Set.mem_iUnion.mpr ⟨0,hx⟩

theorem cuts_countable (h : S.Countable) : (cuts S).Countable := by
  apply Set.countable_iUnion
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [cutLevels]
    exact ih.union (ih.biUnion fun _ _ => ih.biUnion fun _ _ => Set.countable_range _)

private theorem cut_mem (ha : a ∈ cuts S) (hb : b ∈ cuts S) (m j : ℕ) :
    Range.cut (duration a b) m j + a ∈ cuts S := by
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp ha
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hb
  have hu := levels_mono S (le_max_left p q) hp
  have hv := levels_mono S (le_max_right p q) hq
  refine Set.mem_iUnion.mpr ⟨max p q + 1,?_⟩
  rw [cutLevels]
  exact Or.inr (Set.mem_iUnion₂.mpr ⟨a,hu,Set.mem_iUnion₂.mpr ⟨b,hv,⟨(m,j),rfl⟩⟩⟩)

structure Mesh (S : Set ℝ) (y : Input) : Prop where
  empty : ∀ {a}, a ∈ S → ∀ B, read y a a B = []
  append : ∀ {a b c}, a ∈ S → b ∈ S → c ∈ S → a ≤ b → b ≤ c →
    ∀ B, read y a c B = read y a b B ++ read y b c B
  steps : ∀ {a b}, a ∈ S → b ∈ S → a ≤ b → ∀ B,
    ∃ (f : ℕ → ℝ) (m : ℕ), Monotone f ∧ f 0 = a ∧ f m = b ∧
      (∀ j, f j ∈ S) ∧ ∀ j < m, (read y (f j) (f (j+1)) B).length ≤ 1

theorem mesh_ae (hS : S.Countable) : ∀ᵐ y ∂law, Mesh (cuts S) y := by
  have h := cuts_countable hS
  have hi : ∀ᵐ ρ ∂process, ∀ a ∈ cuts S, ρ (a,a) = empty :=
    (ae_ball_iff h).mpr fun a _ => inactive (le_refl a)
  have hc : ∀ᵐ ρ ∂process, ∀ a ∈ cuts S, ∀ b ∈ cuts S, ∀ c ∈ cuts S, a ≤ b → b ≤ c →
      ρ (a,c) = KPZ.join (ρ (a,b),ρ (b,c)) :=
    (ae_ball_iff h).mpr fun _ _ => (ae_ball_iff h).mpr fun _ _ => (ae_ball_iff h).mpr fun _ _ =>
      ae_all_iff.mpr fun h₁ => ae_all_iff.mpr fun h₂ => concat h₁ h₂
  have hs : ∀ᵐ ρ ∂process, ∀ a ∈ cuts S, ∀ b ∈ cuts S, ∀ B : Box,
      ∃ m : ℕ, 0 < m ∧ Range.Isolated (duration a b) m B (timeShift a ρ) :=
    (ae_ball_iff h).mpr fun a _ => (ae_ball_iff h).mpr fun b _ =>
      (timeShift_law a).quasiMeasurePreserving.ae (Range.isolated _)
  filter_upwards [timeline_law.quasiMeasurePreserving.ae (hi.and (hc.and hs))]
    with y ⟨hy,hc',hs'⟩
  refine ⟨fun ha B => congrFun (hy _ ha) B,
    fun ha hb hc h₁ h₂ B => congrFun (hc' _ ha _ hb _ hc h₁ h₂) B,?_⟩
  intro a b ha hb hab B
  obtain ⟨m,hm,he⟩ := hs' a ha b hb B
  refine ⟨fun j => Range.cut (duration a b) m j + a,m,
    fun _ _ h => add_le_add_left (Range.cut_mono _ _ h) _,?_,?_,cut_mem ha hb m,
    fun j hj => he ⟨j,hj⟩⟩
  · simp [Range.cut]
  · dsimp only
    rw [Range.cut_last _ hm,Comparison.Endpoint.span hab,sub_add_cancel]

end Band

end Coordinates

end Response

end
end KPZ
