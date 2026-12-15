module

public import KPZ.HeightMoments.Path

@[expose] public section

namespace KPZ.HeightMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Set

variable {t : ℝ≥0} {a b u v : ℝ} {f g : ℝ → ℝ}

def cuts (t : ℝ≥0) : Set ℝ :=
  insert (t:ℝ) (range ((↑) : ℚ → ℝ) ∩ Icc 0 (t:ℝ))

theorem cuts_countable (t : ℝ≥0) : (cuts t).Countable :=
  ((countable_range _).mono inter_subset_left).insert _

theorem cuts_sub (t : ℝ≥0) : cuts t ⊆ Icc 0 (t:ℝ) := by
  rintro x (rfl|hx)
  · exact ⟨t.coe_nonneg,le_rfl⟩
  exact hx.2

theorem cut_nat (n : ℕ) (h : (n:ℝ) ≤ t) : (n:ℝ) ∈ cuts t :=
  Or.inr ⟨⟨(n:ℚ),by simp⟩,Nat.cast_nonneg _,h⟩

theorem cut_zero (t : ℝ≥0) : (0:ℝ) ∈ cuts t := by simpa using cut_nat 0 (by simp : ((0:ℕ):ℝ) ≤ t)

theorem cut_end (t : ℝ≥0) : (t:ℝ) ∈ cuts t := mem_insert _ _

theorem cut_between (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t) :
    ∃ q ∈ cuts t, a < q ∧ q < b := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hab
  exact ⟨q,Or.inr ⟨⟨q,rfl⟩,ha.trans hq.le,hq'.le.trans hb⟩,hq,hq'⟩

def Extension (t : ℝ≥0) (f g : ℝ → ℝ) : Prop :=
  MonotoneOn g (Icc 0 t) ∧ EqOn g f (cuts t)

def extend (t : ℝ≥0) (f : ℝ → ℝ) (a : ℝ) :=
  sSup (f '' (cuts t ∩ Iic a))

theorem extend_spec (h : MonotoneOn f (cuts t)) : Extension t f (extend t f) := by
  have hb (a : ℝ) : BddAbove (f '' (cuts t ∩ Iic a)) := by
    refine ⟨f t,?_⟩
    rintro _ ⟨q,⟨hq,_⟩,rfl⟩
    exact h hq (cut_end _) (cuts_sub _ hq).2
  constructor
  · intro a ha b _ hab
    exact csSup_le_csSup (hb b) ⟨f 0,0,⟨cut_zero _,ha.1⟩,rfl⟩
      (image_mono (inter_subset_inter_right _ (Iic_subset_Iic.mpr hab)))
  intro a ha
  apply IsGreatest.csSup_eq
  refine ⟨⟨a,⟨ha,le_rfl⟩,rfl⟩,?_⟩
  rintro _ ⟨q,⟨hq,hqa⟩,rfl⟩
  exact h hq ha hqa

/-- Cumulative scores on either side of a cut lie between the preceding
and following observed values. -/
def Boundary (t : ℝ≥0) (f : ℝ → ℝ) (a u : ℝ) : Prop :=
  (∀ q ∈ cuts t, q < a → f q ≤ u) ∧
  (∀ q ∈ cuts t, a < q → u ≤ f q)

theorem Extension.boundary (h : Extension t f g) (ha : a ∈ Icc 0 (t:ℝ)) :
    Boundary t f a (g a) :=
  ⟨fun _ hq hqa => (h.2 hq).ge.trans (h.1 (cuts_sub _ hq) ha hqa.le),
   fun _ hq haq => (h.1 ha (cuts_sub _ hq) haq.le).trans_eq (h.2 hq)⟩

theorem Extension.limit {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → ℝ}
    (h : Extension t f g) (hx : ∀ᶠ i in l, x i ∈ Icc 0 (t:ℝ))
    (ha : Tendsto x l (𝓝 a)) (hu : Tendsto (g ∘ x) l (𝓝 u)) : Boundary t f a u := by
  constructor
  · intro q hq hqa
    apply ge_of_tendsto hu
    filter_upwards [hx,ha.eventually (lt_mem_nhds hqa)] with i hi hi'
    exact (h.boundary hi).1 q hq hi'
  intro q hq haq
  apply le_of_tendsto hu
  filter_upwards [hx,ha.eventually (gt_mem_nhds haq)] with i hi hi'
  exact (h.boundary hi).2 q hq hi'

end
end KPZ.HeightMoments
