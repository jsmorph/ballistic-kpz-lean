module

public import KPZ.Lattice.Classes

@[expose] public section

namespace KPZ.Lattice

open MeasureTheory ProbabilityTheory Penalty Real Set
open scoped Classical
noncomputable section

def distance (x y : Point) := max (y.1-x.1).natAbs (y.2-x.2).natAbs

def cost : Point → List Point → ℕ
  | _, [] => 0
  | x, y::ys => distance x y + cost y ys

theorem length_le (x : Point) (w : List Point) : length x w ≤ 2*cost x w := by
  induction w generalizing x with
  | nil => simp [length,cost]
  | cons y ys ih =>
    specialize ih y
    simp only [length,step,cost,distance]
    omega

def Valid (z : Point) (L b : ℕ) (w : List Point) :=
  cost z w ≤ L ∧ ∀ y, w.count y ≤ b

abbrev Lists (z : Point) (L b : ℕ) := {w : List Point // Valid z L b w}

def bestList (z : Point) (L b : ℕ) (f : Point → ℝ) :=
  ⨆ w : Lists z L b, (w.val.map f).sum

variable {z : Point} {L b : ℕ} {f : Point → ℝ} {w : List Point}

instance (z L b) : Nonempty (Lists z L b) := ⟨⟨[],by simp [Valid,cost]⟩⟩

theorem Valid.tour (h : Valid z L b w) : Tour z (2*L) w.toFinset :=
  (tour_list z w).mono ((length_le z w).trans (Nat.mul_le_mul_left 2 h.1))

theorem Valid.upper (h : Valid z L b w) (hf : ∀ y, 0 ≤ f y) :
    (w.map f).sum ≤ b * maximum (ball z (2*L)) z (2*L) f := by
  rw [Finset.sum_list_map_count]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.tour.le_maximum h.tour.subset_ball f)
    (Nat.cast_nonneg b))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.2 y)) (hf y)

theorem bestList_le (hf : ∀ y, 0 ≤ f y) :
    bestList z L b f ≤ b * maximum (ball z (2*L)) z (2*L) f :=
  ciSup_le fun w => w.prop.upper hf

theorem Valid.le_bestList (h : Valid z L b w) (hf : ∀ y, 0 ≤ f y) :
    (w.map f).sum ≤ bestList z L b f := by
  have hu : BddAbove (range fun w : Lists z L b => (w.val.map f).sum) :=
    ⟨_,by rintro _ ⟨v,rfl⟩; exact v.prop.upper hf⟩
  exact le_ciSup (f := fun w : Lists z L b => (w.val.map f).sum) hu ⟨w,h⟩

theorem bestList_nonneg (hf : ∀ y, 0 ≤ f y) (z L b) : 0 ≤ bestList z L b f := by
  simpa using Valid.le_bestList (w := []) (z := z) (L := L) (b := b)
    (by simp [Valid,cost]) hf

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Z : Point → Ω → ℝ} {p : ℝ → ℝ}

theorem measurable_bestList (hZ : ∀ y, Measurable (Z y)) (z L b) :
    Measurable (fun ω => bestList z L b (fun y => Z y ω)) := by
  apply Measurable.iSup
  intro w
  simp only [Finset.sum_list_map_count,nsmul_eq_mul]
  exact Finset.measurable_fun_sum _ fun y _ => measurable_const.mul (hZ y)

variable [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sparse_list (c : Point → ι) (hZ : ∀ y, Measurable (Z y))
    (hn : ∀ y ω, 0 ≤ Z y ω) (hp : ∀ u > 0, 0 ≤ p u)
    (hi : IntegrableOn (fun u => √(p u)) (Ioi 0))
    (hc : ∀ (S : Finset Point) i, IndependentOn μ Z (S.filter (fun y => c y = i)))
    (ht : ∀ u > 0, ∀ y, μ.real (above Z u y) ≤ p u) (z L b) :
    Integrable (fun ω => bestList z L b (fun y => Z y ω)) μ ∧
      (∫ ω, bestList z L b (fun y => Z y ω) ∂μ) ≤
        24*b*Fintype.card ι*(L+1)*∫ u in Ioi (0:ℝ), √(p u) := by
  obtain ⟨hI,hb⟩ := sparse_classes (c := c) (fun y _ => hZ y) hp hi
    (hc (ball z (2*L))) (fun u hu y _ => ht u hu y) z (2*L)
  have H := hI.const_mul (b:ℝ)
  have ha (ω : Ω) := bestList_le (z := z) (L := L) (b := b)
    (f := fun y => Z y ω) (fun y => hn y ω)
  have h := H.mono_nonneg (measurable_bestList hZ z L b).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => bestList_nonneg (fun y => hn y ω) z L b)
    (Filter.Eventually.of_forall ha)
  refine ⟨h,(integral_mono h H ha).trans ?_⟩
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg b)).trans
  push_cast
  have h0 : 0 ≤ ∫ u in Ioi (0:ℝ), √(p u) := integral_nonneg fun _ => sqrt_nonneg _
  apply sub_nonneg.mp
  ring_nf
  positivity

end
end KPZ.Lattice
