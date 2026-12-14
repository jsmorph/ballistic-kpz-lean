module

public import KPZ.Fields.Cone

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Real

variable {ι : Type*} {s t : ℝ≥0} {x y z : ℤ} {a b p q : ℝ} {ω η : Slice}

def Affordable (t : ℝ≥0) (x y : ℤ) (a : ℝ) (ω : Slice) : Prop :=
  ∃ k : ℕ, passageScore x y ω = ↑k ∧ speed*t - (k : ℝ) ≤ a

theorem affordable_measurable (t : ℝ≥0) (x y : ℤ) (a : ℝ) :
    MeasurableSet {ω | Affordable t x y a ω} := by
  simp only [Affordable,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun _ => (passageScore_measurable _ _ _).inter (MeasurableSet.const _)

theorem Affordable.mono (h : Affordable t x y a ω) (ha : a ≤ b) :
    Affordable t x y b ω := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨k,hk,h.trans ha⟩

theorem Affordable.append (h : Affordable s x y a ω) (g : Affordable t y z b η)
    (hω : Consistent ω) (hη : Consistent η) (hd : FiniteDepth (join (ω,η)) x) :
    Affordable (s+t) x z (a+b) (join (ω,η)) := by
  obtain ⟨k,hk,he⟩ := h
  obtain ⟨l,hl,hf⟩ := g
  obtain ⟨n,hn,h'⟩ := passage_join hω hη hd hk hl
  refine ⟨n,hn,?_⟩
  push_cast
  linarith [show (k : ℝ) + l ≤ n by exact_mod_cast h']

theorem Affordable.le (h : Affordable t x y a ω) : Q0 t x y ω ≤ a := by
  obtain ⟨k,hk,h⟩ := h
  rwa [Q0,score0_eq hk]

def RouteBound (t : ℝ≥0) (X Y : ι → ℤ) (a p : ℝ) : Prop :=
  (clocks t).real {ω | ¬∀ i, Affordable t (X i) (Y i) a ω} ≤ p

def BothWays (t : ℝ≥0) (X Y : ι → ℤ) (a p : ℝ) : Prop :=
  RouteBound t X Y a p ∧ RouteBound t Y X a p

variable {X Y Z : ι → ℤ}

theorem RouteBound.mono (h : RouteBound t X Y a p) (ha : a ≤ b) (hp : p ≤ q) :
    RouteBound t X Y b q := by
  apply le_trans _ (h.trans hp)
  apply measureReal_mono _ (measure_ne_top _ _)
  exact fun _ hn hg => hn fun i => (hg i).mono ha

theorem BothWays.mono (h : BothWays t X Y a p) (ha : a ≤ b) (hp : p ≤ q) :
    BothWays t X Y b q := ⟨h.1.mono ha hp,h.2.mono ha hp⟩

theorem RouteBound.reindex {κ : Type*} (h : RouteBound t X Y a p) (f : κ → ι) :
    RouteBound t (X ∘ f) (Y ∘ f) a p := by
  apply le_trans _ h
  apply measureReal_mono _ (measure_ne_top _ _)
  exact fun _ hn hg => hn fun i => hg (f i)

theorem BothWays.zero (X : ι → ℤ) : BothWays 0 X X 0 0 := by
  have h : RouteBound 0 X X 0 0 := by
    apply le_of_eq
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
    suffices ∀ᵐ ω ∂clocks 0, ∀ i, Affordable 0 (X i) (X i) 0 ω from ae_iff.mp this
    filter_upwards [finite_depth 0] with ω hd
    intro i
    obtain ⟨k,hk,_⟩ := score_above
      ((Reversal.score_threshold (hd (X i))).mpr ⟨∅,Leg.wait _ (X i)⟩)
    exact ⟨k,hk,by simp⟩
  exact ⟨h,h⟩

theorem RouteBound.append [Countable ι] (h : RouteBound s X Y a p) (g : RouteBound t Y Z b q) :
    RouteBound (s+t) X Z (a+b) (p+q) := by
  have hm (r : ℝ≥0) (A B : ι → ℤ) (c : ℝ) :
      MeasurableSet {ω | ¬∀ i, Affordable r (A i) (B i) c ω} := by
    change MeasurableSet {ω | ∀ i, Affordable r (A i) (B i) c ω}ᶜ
    apply MeasurableSet.compl
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => affordable_measurable _ _ _ _
  unfold RouteBound
  rw [← (join_clocks s t).measureReal_preimage (hm _ _ _ _).nullMeasurableSet]
  have h₁ := (measurePreserving_fst (ν := clocks t)).measureReal_preimage
    (hm s X Y a).nullMeasurableSet (μa := (clocks s).prod (clocks t))
  have h₂ := (measurePreserving_snd (μ := clocks s)).measureReal_preimage
    (hm t Y Z b).nullMeasurableSet (μa := (clocks s).prod (clocks t))
  apply le_trans _ ((measureReal_union_le _ _).trans
    (add_le_add (h₁.le.trans h) (h₂.le.trans g)))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (clocks_consistent s),
    Measure.quasiMeasurePreserving_snd.ae (clocks_consistent t),
    (join_clocks s t).quasiMeasurePreserving.ae (finite_depth (s+t))] with w h₁ h₂ hd
  intro hn
  by_contra hh
  apply hn
  intro i
  have hf : ∀ j, Affordable s (X j) (Y j) a w.1 := by_contra fun e => hh (.inl e)
  have hg : ∀ j, Affordable t (Y j) (Z j) b w.2 := by_contra fun e => hh (.inr e)
  exact (hf i).append (hg i) h₁ h₂ (hd _)

theorem BothWays.append [Countable ι] (h : BothWays s X Y a p) (g : BothWays t Y Z b q) :
    BothWays (s+t) X Z (a+b) (p+q) := by
  refine ⟨h.1.append g.1,?_⟩
  rw [add_comm s t,add_comm a b,add_comm p q]
  exact g.2.append h.2

def pairCount [Fintype ι] (X Y : ι → ℤ) : ℕ :=
  (Finset.univ.image fun i => (X i,Y i)).card

theorem pairCount_flip [Fintype ι] (X Y : ι → ℤ) : pairCount Y X ≤ pairCount X Y := by
  unfold pairCount
  have h := Finset.card_image_le
    (s := Finset.univ.image fun i => (X i,Y i)) (f := Prod.swap)
  rw [Finset.image_image] at h
  exact h

theorem RouteBound.of_pairs [Fintype ι] {N : ℝ}
    (hc : (pairCount X Y : ℝ) ≤ N) (hp : 0 ≤ p)
    (h : ∀ i, (clocks t).real {ω | ¬Affordable t (X i) (Y i) a ω} ≤ p) :
    RouteBound t X Y a (N*p) := by
  let S := Finset.univ.image fun i => (X i,Y i)
  let F (z : ℤ × ℤ) := {ω | ¬Affordable t z.1 z.2 a ω}
  have hs : {ω | ¬∀ i, Affordable t (X i) (Y i) a ω} ⊆ ⋃ z ∈ S, F z := by
    intro ω he
    obtain ⟨i,hi⟩ := not_forall.mp he
    exact Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),hi⟩⟩
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ S, p := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact h i
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc hp

theorem BothWays.of_pairs [Fintype ι] {N d : ℝ}
    (hc : (pairCount X Y : ℝ) ≤ N) (hp : 0 ≤ p)
    (hd : ∀ i, |(Y i : ℝ) - X i| ≤ d)
    (h : ∀ x y : ℤ, |(y : ℝ)-x| ≤ d →
      (clocks t).real {ω | ¬Affordable t x y a ω} ≤ p) :
    BothWays t X Y a (N*p) := by
  refine ⟨RouteBound.of_pairs hc hp (fun i => h _ _ (hd i)),?_⟩
  apply RouteBound.of_pairs ((Nat.cast_le.mpr (pairCount_flip X Y)).trans hc) hp
  intro i
  exact h _ _ (by rw [abs_sub_comm]; exact hd i)

end
end KPZ.Fields
