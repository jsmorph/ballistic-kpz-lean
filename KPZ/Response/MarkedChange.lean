module

public import KPZ.Response.BandMark

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

open Calibration

variable {u v H L m ξ C : ℝ} {t : ℝ≥0} {c : ℤ} {y z : Input} {B D : Box} {S : Set ℝ}

private theorem same_read (h : Set.EqOn y z (rectangle u v D)) (hB : B ⊆ D)
    {a b : ℝ} (ha : u ≤ a) (hb : b ≤ v) :
    read y a b B = read z a b B :=
  local_read fun i h₁ h₂ x hx => h (show (i,x) ∈ rectangle u v D from
    ⟨(Int.floor_mono ha).trans h₁,h₂.trans_le (Int.ceil_mono hb),hB hx⟩)

theorem Positioned.transfer {n : ℕ} {r : History} {x : ℤ} {w : List Move}
    (p : Positioned u v B H y n r x w) (huv : u ≤ v)
    (h : Set.EqOn y z (rectangle u v D)) (hB : B ⊆ D) :
    Positioned u v B H z n r x w := by
  refine ⟨p.start,p.finish,p.path,?_⟩
  intro M hm
  obtain ⟨a,ha,b,hb,hab,he,hf,hg⟩ := p.approx M hm
  obtain ⟨h₁,h₂⟩ := grid_bounds huv ha
  refine ⟨a,ha,b,hb,hab,?_,?_,hg⟩
  · rwa [← same_read h hB le_rfl h₂]
  · rwa [← same_read h hB h₁ (grid_bounds huv hb).2]

structure Marked (t : ℝ≥0) (u v : ℝ) (c : ℤ) (m H L : ℝ) (y : Input) : Prop where
  gain : ∃ n r x w, Positioned u v (inner t c) H y n r x w
  bound : ∀ B ⊆ outer t c, ∀ M n r x w, Positioned u v B M y n r x w →
    M ≤ L ∧ (spatialWidth t ≤ travel w → M ≤ -4*L)
  share : ∀ B ⊆ outer t c, ∀ n r x w k s z f,
    Positioned u v B (H-m*beta t) y n r x w →
    Positioned u v B (H-m*beta t) y k s z f →
    ∃ i j, n+i = k+j ∧ Uses r x w i ∧ Uses s z f j

theorem Marked.transfer (h : Marked t u v c m H L y) (huv : u ≤ v)
    (he : Set.EqOn y z (rectangle u v (outer t c))) : Marked t u v c m H L z := by
  obtain ⟨n,r,x,w,hp⟩ := h.gain
  exact ⟨⟨n,r,x,w,hp.transfer huv he (inner_subset _ _)⟩,
    fun B hB M n r x w p => h.bound B hB M n r x w (p.transfer huv he.symm hB),
    fun B hB n r x w k s z f p q => h.share B hB n r x w k s z f
      (p.transfer huv he.symm hB) (q.transfer huv he.symm hB)⟩

theorem Change.marked (h : Change t u v c S m ξ C) (huv : u ≤ v)
    (hg : grid u v ⊆ S) : ∃ d : Change t u v c S m ξ C,
      ∀ y ∈ d.good, Marked t u v c m d.H d.L y := by
  let P := result t u v c S m h.H h.L ∩ {y | Marked t u v c m h.H h.L y}
  have hp : Depends (rectangle u v (outer t c)) P :=
    fun _ _ he => and_congr (result_depends huv he)
      ⟨fun hy => Marked.transfer hy huv he,fun hz => Marked.transfer hz huv he.symm⟩
  have he : h.good ≤ᵐ[law] P := by
    filter_upwards [regular,mesh_ae (grid_countable u v)] with y hy hm hy'
    obtain ⟨h₁,h₂,h₃⟩ := h.output hy'
    exact ⟨h.output hy',positioned huv hy h₁,
      fun _ hB _ _ _ _ _ q => q.bound huv hg hB h₂,
      fun _ hB _ _ _ _ _ _ _ _ =>
        h₃.marked huv hy hm (subset_cuts _) hB⟩
  obtain ⟨U,hu,hU,hd,hd',hm⟩ := h.add.strengthen (rect_mono (inner_subset _ _))
    h.measurable h.test hp he
  exact ⟨{h with
    good := U
    measurable := hU
    localGood := hd
    localTest := hd'
    test := hm
    output := fun _ hy => (hu hy).1},fun _ hy => (hu hy).2⟩

/-- The change in (enc-force) with a local output test at both marked
sides of every ring and on any prescribed countable family of time cuts. -/
theorem marked_change (hm : 1 ≤ m) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∃ b : ℝ, 0 < b ∧ b ≤ t/2 ∧
      ∀ (u : ℝ) (c : ℤ) (S : Set ℝ), S.Countable →
      ∃ d : Change t u (u+b) c (S ∪ grid u (u+b)) m ξ C,
        ∀ y ∈ d.good, Marked t u (u+b) c m d.H d.L y := by
  obtain ⟨C,hC,h⟩ := encounter_change hm hξ hξ'
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with t ht
  obtain ⟨b,hb,hb',hh⟩ := ht
  refine ⟨b,hb,hb',?_⟩
  intro u c S hS
  obtain ⟨d⟩ := hh u c _ (hS.union (grid_countable u (u+b)))
  exact d.marked (le_add_of_nonneg_right hb.le) Set.subset_union_right

end Band

end Coordinates

end Response

end
end KPZ
