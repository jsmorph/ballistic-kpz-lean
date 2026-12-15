module

public import KPZ.EnvelopeMotion.Ratio

@[expose] public section

namespace KPZ.EnvelopeMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion
open RealMotion Fields.Contact

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

variable {α f Δ K : ℝ} {T L : ℝ≥0}

structure Scales (α : ℝ) (T L : ℝ≥0) : Prop where
  one : 1 ≤ L
  time : T ≤ L
  small : ∀ t : ℝ≥0, 1 ≤ t → beta t ≤ 2*realScale α t
  short : ∀ t : ℝ≥0, 1 ≤ t → spatialWidth t ≤ 2*realSpan α t
  large : ∀ t : ℝ≥0, 1 ≤ t → realScale α t ≤ beta (L*t)
  long : ∀ t : ℝ≥0, 1 ≤ t → realSpan α t ≤ spatialWidth (L*t)

theorem scales (hc : Comparable α) (ha : 0 ≤ α) (ha' : α ≤ 1) (T : ℝ≥0) :
    ∃ L : ℝ≥0, Scales α T L := by
  obtain ⟨M,_,hm⟩ := hc.uniform ha ha'
  obtain ⟨L,hL,hT,hl⟩ := dilate M T
  exact ⟨L,hL,hT,fun t ht => (hm t ht).1,fun t ht => (hm t ht).2.2.1,
    fun t ht => (hm t ht).2.1.trans (hl t ht).1,
    fun t ht => (hm t ht).2.2.2.trans (hl t ht).2⟩

theorem Scales.grow (h : Scales α T L) (ht : 1 ≤ t) :
    beta (L*t) ≤ (L:ℝ)*beta t ∧ spatialWidth (L*t) ≤ (L:ℝ)*spatialWidth t := by
  have ht' := zero_lt_one.trans_le ht
  have hl := zero_lt_one.trans_le h.one
  have h₀ : ((L*t:ℝ≥0):ℝ) ≤ (L:ℝ)*t := by rw [NNReal.coe_mul]
  exact ⟨Comparison.Perturb.compare_beta ht' (mul_pos hl ht') h.one h₀,
    Comparison.Motion.compare_width (mul_pos hl ht') ht' h.one h₀⟩

theorem Scales.allowance (h : Scales α T L) (hn : 1 ≤ n) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (h₀ : Δ ≤ realScale α n) (h₁ : Δ ≤ realScale α t) : Allowance (L*n) t (L*r) Δ := by
  constructor
  · exact (h₀.trans (h.large n hn)).trans
      (le_mul_of_one_le_left (beta_pos _).le (by norm_num))
  exact (h₁.trans ((h.large t ht).trans (h.grow ht).1)).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right L.coe_nonneg hr) (beta_pos _).le)

def Site (α : ℝ) (T n : ℝ≥0) (i : ℤ) := |(i:ℝ)| ≤ T*realSpan α n

structure Domain (α : ℝ) (T : ℝ≥0) (δ : ℝ) (n : ℝ≥0) (a d : ℝ) (i : ℤ) : Prop
    extends Slab Set.univ (T*n) a d where
  gap : δ*n ≤ d-a
  initial : Site α T n i

def Endpoints (α : ℝ) (T : ℝ≥0) (δ : ℝ) (n : ℝ≥0) (a d : ℝ) (i o : ℤ) (ρ : Timeline) :=
  Domain α T δ n a d i ∧ reaches false (ρ (a,d)) i o ∧
    (Site α T n o ∨ passage a d i o ρ ≤ passage a d i i ρ + realScale α n)

theorem Site.near (hi : Site α T n i) (s : Scales α T L) (hn : 1 ≤ n) :
    Near (L*n) (size L δ) i := by
  have ht : (T:ℝ) ≤ size L δ := (NNReal.coe_le_coe.mpr s.time).trans (le_max_left _ _)
  apply le_trans hi
  apply le_trans (mul_le_mul_of_nonneg_left (s.long n hn) T.coe_nonneg)
  exact mul_le_mul_of_nonneg_right ht
    (spatialWidth_pos (zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le s.one hn))).le

theorem Domain.promote (h : Domain α T δ n a d i) (s : Scales α T L) (hd : 0 < δ)
    (hn : 1 ≤ n) : Slab Set.univ (L*n) a d ∧ ((L*n:ℝ≥0):ℝ) ≤ size L δ*(d-a) ∧
      Near (L*n) (size L δ) i := by
  have ht := NNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right s.time (zero_le_one.trans hn))
  refine ⟨⟨h.start,h.finish,(neg_le_neg ht).trans h.left,h.time,h.right.trans ht⟩,?_,
    h.initial.near s hn⟩
  calc
    _ = (L:ℝ)/δ*(δ*n) := by rw [NNReal.coe_mul]; field_simp
    _ ≤ _ := mul_le_mul (le_max_right _ _) h.gap (by positivity)
      (L.coe_nonneg.trans (le_max_left _ _))

theorem Domain.fixed (h : Domain α T δ n a d i) (s : Scales α T L) (hd : 0 < δ)
    (hn : 1 ≤ n) (ho : Site α T n o) : Compact Set.univ (L*n) (size L δ) a d i o := by
  obtain ⟨h₁,h₂,h₃⟩ := h.promote s hd hn
  exact ⟨h₁,h₂,h₃,ho.near s hn⟩

theorem Endpoints.problem (h : Endpoints α T δ n a d i o ρ)
    (s : Scales α T L) (hd : 0 < δ) (hn : 1 ≤ n) :
    Problem Set.univ (L*n) (size L δ) a d i o ρ := by
  obtain ⟨hw,hp,ho|ho⟩ := h
  · exact Problem.fixed (hw.fixed s hd hn ho) hp
  obtain ⟨h₁,h₂,h₃⟩ := hw.promote s hd hn
  exact Problem.free h₁ h₂ h₃ hp (by linarith only [ho,s.large n hn,beta_pos (L*n)])

end
end KPZ.EnvelopeMotion
