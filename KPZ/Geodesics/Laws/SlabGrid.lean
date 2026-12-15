module

public import KPZ.Geodesics.Laws.Groups
public import KPZ.Geodesics.Laws.Vertices

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

namespace Laws

open Intrinsic Intervals Interpolation Fields Calibration
open KPZDirectedLandscape.FieldProbability

variable {W A : ℕ → ℝ} {k : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T : ℝ≥0}
  {i j o : ℤ} {n m : ℕ} {ρ : Timeline} {w α : ℝ}
  {q : R4up} {v : Vertex} {l : ℤ}

open ProbabilityTheory

variable {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
  {S : ι → Finset ℝ}

def slabTimes (n : ℕ) (s t : ℝ) : Finset ℝ :=
  (Finset.Icc (coord s n) (coord t n)).image Int.cast

theorem coord_mono (n : ℕ) {s t : ℝ} (h : s ≤ t) : coord s n ≤ coord t n :=
  Int.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n))

theorem slab_mem (n : ℕ) {s t a : ℝ} (hs : s ≤ a) (ht : a ≤ t) :
    (coord a n:ℝ) ∈ slabTimes n s t :=
  Finset.mem_image.mpr ⟨_,Finset.mem_Icc.mpr ⟨coord_mono _ hs,coord_mono _ ht⟩,rfl⟩

theorem slab_before (n : ℕ) {s t u v : ℝ} (h : t ≤ u) :
    Before (slabTimes n s t) (slabTimes n u v) := by
  intro a ha b hb
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  exact Int.cast_le.mpr ((Finset.mem_Icc.mp hi).2.trans
    ((coord_mono n h).trans (Finset.mem_Icc.mp hj).1))

omit [Fintype ι] in
theorem slab_separate {s t : ι → ℝ} (hs : ∀ i, s i < t i)
    (hd : Pairwise (fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j)))) (n : ℕ) :
    SeparatedTimes (fun i => slabTimes n (s i) (t i)) := by
  intro i j hij
  have h := hd hij
  dsimp only at h
  rw [Set.Ioo_disjoint_Ioo,min_le_iff,le_max_iff,le_max_iff] at h
  exact (h.imp (fun he => slab_before n (he.resolve_left (hs i).not_ge))
    (fun he => slab_before n (he.resolve_right (hs j).not_ge)))

def selected (n : ℕ) (w : ℝ) (z : R4up) := gridPoint n w (vertex n w z)

theorem value_uses {s t : ℝ} (z : SlabPoints s t) (hn : 0 < n) (hw : 0 < w)
    (hv : (vertex n w z.val).2.1 < (vertex n w z.val).2.2.2) (α : ℝ) :
    ∃ g : (cells (slabTimes n s t) → Slice) → ℝ, Measurable g ∧
      ∀ ρ, Intervals.Coherent (slabTimes n s t) ρ →
        g ((cells (slabTimes n s t)).restrict ρ) =
          Intrinsic.field n w α ρ (selected n w z.val) := by
  let v := vertex n w z.val
  have hs : (v.2.1:ℝ) ∈ slabTimes n s t :=
    slab_mem n z.property.1 (z.val.property.le.trans z.property.2)
  have ht : (v.2.2.2:ℝ) ∈ slabTimes n s t :=
    slab_mem n (z.property.1.trans z.val.property.le) z.property.2
  obtain ⟨g,hm,hg⟩ := reconstruct hs ht
  refine ⟨fun ω => (score0 v.1 v.2.2.1 (g ω)-speed*duration v.2.1 v.2.2.2)/α,
    by fun_prop,?_⟩
  intro ρ hc
  dsimp only
  rw [hg ρ hc,selected,gridPoint_grid hn hw hv]

theorem grid_independent {s t : ι → ℝ} (hs : ∀ i, s i < t i)
    (hd : Pairwise (fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))))
    (z : (i : ι) → κ i → SlabPoints (s i) (t i)) (hw : Tendsto W atTop atTop)
    (A : ℕ → ℝ) :
    ∀ᶠ n in atTop, iIndepFun (β := fun i => κ i → ℝ)
      (fun i (ρ : Timeline) j => Intrinsic.field n (W n) (A n) ρ
        (selected n (W n) (z i j).val)) process := by
  have hv : ∀ᶠ n in atTop, ∀ i j, (vertex n (W n) (z i j).val).2.1 <
      (vertex n (W n) (z i j).val).2.2.2 :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => vertex_order _ _
  filter_upwards [eventually_gt_atTop 0,hw.eventually_gt_atTop 0,hv] with n hn hw h
  apply uses_independent (slab_separate hs hd n)
  intro i
  choose g hm he using fun j => value_uses (z i j) hn hw (h i j) (A n)
  exact ⟨fun ω j => g j ω,Measurable.of_eval hm,fun ρ hc => funext fun j => he j ρ hc⟩

end Laws

end
end KPZ.Geodesics
