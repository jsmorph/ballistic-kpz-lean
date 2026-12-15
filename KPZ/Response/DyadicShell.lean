module

public import KPZ.Response.ShellFrequency
public import KPZ.Response.CenterDensity

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Shell

def band (h : ℕ) : Set Tile := {q | -(h:ℤ) ≤ q.1 ∧ q.1 < h}

/-- At level zero the two central unit intervals form one shell.
Level i+1 has distances from 2^i to 2^(i+1), on both sides. -/
def region (i : ℕ) : Set Tile := band (2^i) \ ⋃ j < i, band (2^j)

theorem band_mono : Monotone band := by
  intro m n h q hq
  unfold band at *
  simp only [Set.mem_ofPred_eq] at *
  omega

theorem region_mono {i j : ℕ} (h : i ≤ j) : region i ⊆ band (2^j) :=
  fun _ hq => band_mono (Nat.pow_le_pow_right (by decide) h) hq.1

theorem region_zero : region 0 = band 1 := by simp [region]

theorem region_succ (i : ℕ) : region (i+1) = band (2^(i+1)) \ band (2^i) := by
  have he : ⋃ j < i+1, band (2^j) = band (2^i) := by
    refine Set.Subset.antisymm ?_ (fun _ h => Set.mem_iUnion₂.mpr ⟨i,Nat.lt_succ_self _,h⟩)
    intro q hq
    obtain ⟨j,hj,h⟩ := Set.mem_iUnion₂.mp hq
    exact band_mono (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hj)) h
  rw [region,he]

theorem covered {i : ℕ} {q : Tile} (h : q ∈ band (2^i)) : ∃ j ≤ i, q ∈ region j := by
  induction i with
  | zero =>
    exact ⟨0,le_rfl,by simpa [region_zero] using h⟩
  | succ i ih =>
    by_cases hi : q ∈ band (2^i)
    · obtain ⟨j,hj,hr⟩ := ih hi
      exact ⟨j,hj.trans (Nat.le_succ _),hr⟩
    · exact ⟨i+1,le_rfl,by rw [region_succ]; exact ⟨h,hi⟩⟩

theorem region_disjoint {i j : ℕ} (h : i < j) : Disjoint (band (2^i)) (region j) :=
  Set.disjoint_left.mpr fun _ hi hj => hj.2 (Set.mem_iUnion₂.mpr ⟨i,h,hi⟩)

theorem regions_pairwise : Pairwise fun i j => Disjoint (region i) (region j) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact (region_disjoint h).mono_left (region_mono le_rfl)
  · exact ((region_disjoint h).mono_left (region_mono le_rfl)).symm

theorem cylinder_mono {a b r s : ℕ} (hab : a ≤ b) (hrs : r ≤ s) :
    cylinder a r ⊆ cylinder b s := by
  rintro q ⟨h₁,h₂,h₃⟩
  have h := band_mono hab (show q ∈ band a from ⟨h₁,h₂⟩)
  exact ⟨h.1,h.2,mem_window.mpr ((mem_window.mp h₃).trans hrs)⟩

/-- Decreasing consecutive dyadic radii, with a common dyadic ratio
of the hole height to the radius. -/
structure Grid (D M : ℕ) where
  level : Fin M → ℕ
  window : Fin M → Window
  depth : ℕ
  deep : 1 ≤ depth
  above : ∀ i, depth ≤ level i
  below : ∀ i, level i + 1 < D
  step : ∀ i j, level i + i.val = level j + j.val
  radius : ∀ i, (window i).radius = 2^level i
  height : ∀ i, (window i).height = 2^(level i-depth)
  width : Antitone (fun i => (window i).width)

namespace Grid

variable {D M B : ℕ} (g : Grid D M)

def low (i : Fin M) : Fin D := ⟨g.level i,(Nat.lt_succ_self _).trans (g.below i)⟩
def high (i : Fin M) : Fin D := ⟨g.level i + 1,g.below i⟩

def rows (i : Fin M) := region (g.level i) ∪ region (g.level i+1)

def distance (j : Fin D) (i : Fin M) := (j.val:ℤ) - g.level i

def close (j : Fin D) (i : Fin M) := j.val ≤ g.level i - g.depth

theorem distance_injective (j : Fin D) : Function.Injective (g.distance j) := by
  intro i l h
  unfold distance at h
  have := g.step i l
  omega

theorem rows_parity (i j : Fin M) (h : i ≠ j) (h' : i.val%2 = j.val%2) :
    Disjoint (g.rows i) (g.rows j) := by
  have := g.step i j
  unfold rows
  simp only [Set.disjoint_union_left,Set.disjoint_union_right]
  exact ⟨⟨regions_pairwise (by omega),regions_pairwise (by omega)⟩,
    regions_pairwise (by omega),regions_pairwise (by omega)⟩

theorem rows_far {j : Fin D} {i : Fin M} (h : g.close j i) : Disjoint (region j.val) (g.rows i) := by
  have := g.above i
  have := g.deep
  unfold close at h
  rw [rows,Set.disjoint_union_right]
  exact ⟨regions_pairwise (by omega),regions_pairwise (by omega)⟩

theorem hole_disjoint {j : Fin D} {i : Fin M} (h : ¬g.close j i) :
    Disjoint ((g.window i).hole) (region j.val) := by
  refine (region_disjoint (not_le.mp h)).mono_left ?_
  rw [Window.hole,g.height]
  exact fun _ hq => ⟨hq.1,hq.2.1⟩

theorem rows_disjoint (i : Fin M) : Disjoint ((g.window i).hole) (g.rows i) := by
  have := g.above i
  have := g.deep
  rw [rows,Set.disjoint_union_right]
  exact ⟨g.hole_disjoint (j := g.low i) (by unfold close low; dsimp; omega),
    g.hole_disjoint (j := g.high i) (by unfold close high; dsimp; omega)⟩

theorem nested {i j : Fin M} (hb : g.depth < B) (h : i.val+B ≤ j.val) :
    cylinder (2^(g.level j+1)) (g.window j).width ⊆ (g.window i).hole := by
  have := g.step i j
  rw [Window.hole,g.height]
  exact cylinder_mono (Nat.pow_le_pow_right (by decide) (by omega))
    (g.width (show i ≤ j by omega))

theorem nested_box {i j : Fin M} (hb : g.depth < B) (h : i.val+B ≤ j.val) :
    (g.window j).box ⊆ (g.window i).hole := by
  rw [Window.box,g.radius]
  exact (cylinder_mono (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) le_rfl).trans
    (g.nested hb h)

end Grid
end Shell

end Coordinates

end Response

end
end KPZ
