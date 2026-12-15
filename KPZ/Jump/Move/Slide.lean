module

public import KPZ.Jump.Move.Frame

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

variable {P Q₀ : FieldLaw} {g₀ : ℝ} {μ μ' : Measure Duo}

theorem Ready.move (h : Ready σ P Q₀ τ M g₀ d ε) (hz : z ∈ positions M g₀)
    (Γ : Frame σ P Q₀ τ M g₀ ε z) (Γ' : Frame σ P Q₀ τ M g₀ ε (z+g₀)) :
    Marginal Γ.law Γ'.law univ (outside M g₀ z) (6*ε) ∧
    Marginal Γ.law Γ'.law (outside M g₀ z) univ (6*ε) := by
  have hi : z ≤ z + g₀ := le_add_of_nonneg_right h.gap.le
  have hj : z-3*g₀ < z+5*g₀ := by linarith [h.gap]
  constructor
  · refine Marginal.mono
      (output_marginal (a := -M-1) (e := M+1) hj ?_) Subset.rfl (outside_subset _ _ _) le_rfl
    intro φ hφ
    have he := h.forward_mean hz (right_mem_Icc.mpr hi) Γ' hφ
    rw [abs_sub_comm] at he
    exact (abs_sub_le _ _ _).trans ((add_le_add
      (h.forward_mean hz (left_mem_Icc.mpr hi) Γ hφ) he).trans (by linarith only [h.error]))
  refine Marginal.mono
    (input_marginal (a := -M-1) (e := M+1) hj ?_) (outside_subset _ _ _) Subset.rfl le_rfl
  intro φ hφ
  have he := h.reverse_mean hz (right_mem_Icc.mpr hi) Γ' hφ
  rw [abs_sub_comm] at he
  exact (abs_sub_le _ _ _).trans ((add_le_add
    (h.reverse_mean hz (left_mem_Icc.mpr hi) Γ hφ) he).trans (by ring_nf;exact le_rfl))

def count (M g : ℝ) := ⌈2*M/g⌉₊+1

def location (M g : ℝ) (i : ℕ) := -M-g+i*g

@[simp] theorem location_zero (M g : ℝ) : location M g 0 = -M-g := by simp [location]

theorem location_succ (M g : ℝ) (i : ℕ) : location M g (i+1) = location M g i + g := by
  unfold location;push_cast;ring

theorem location_end (hM : 1 ≤ M) (hg : 0 < g₀) :
    location M g₀ (count M g₀) ∈ Icc M (M+g₀) := by
  have hm : 0 ≤ 2*M/g₀ := by have hm' := zero_le_one.trans hM;positivity
  have h₁ := (div_le_iff₀ hg).mp (Nat.le_ceil (2*M/g₀))
  have h₂ := (lt_div_iff₀ hg).mp (show (⌈2*M/g₀⌉₊:ℝ)-1 < 2*M/g₀ from
    sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hm))
  unfold location count
  push_cast
  constructor <;> linarith

theorem location_range (hM : 1 ≤ M) (hg : 0 < g₀) (hi : i ≤ count M g₀) :
    location M g₀ i ∈ Icc (-M-g₀) (M+g₀) := by
  refine ⟨le_add_of_nonneg_right (by positivity),le_trans ?_ (location_end hM hg).2⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hg.le)

theorem location_mem (hM : 1 ≤ M) (hg : 0 < g₀) (hi : i ≤ count M g₀) :
    location M g₀ i ∈ positions M g₀ := by
  obtain ⟨hl,hr⟩ := location_range hM hg hi
  exact ⟨by linarith,by linarith⟩

structure Slide (μ μ' : Measure Duo) (M g ε : ℝ) where
  law : ℕ → Measure Duo
  probability : ∀ i, IsProbabilityMeasure (law i)
  left : ∀ i, i ≤ count M g →
    Marginal (law i) μ (Icc (-M-2) (location M g i)) univ (2*ε)
  right : ∀ i, i ≤ count M g →
    Marginal (law i) μ' univ (Icc (location M g i+g) (M+2)) ε
  move : ∀ i, i < count M g →
    Marginal (law i) (law (i+1)) univ (outside M g (location M g i)) (6*ε) ∧
    Marginal (law i) (law (i+1)) (outside M g (location M g i)) univ (6*ε)

attribute [instance] Slide.probability

theorem Ready.slide (h : Ready σ P Q₀ τ M g₀ d ε) :
    Nonempty (Slide (base σ P τ M) (base σ Q₀ τ M) M g₀ ε) := by
  let n := count M g₀
  let Γ (i : ℕ) : Frame σ P Q₀ τ M g₀ ε (location M g₀ (min i n)) :=
    Classical.choice (h.frame _ (location_mem h.radius h.gap (min_le_right i n)))
  refine ⟨⟨fun i => (Γ i).law,fun i => inferInstance,?_,?_,?_⟩⟩
  · intro i hi
    have he := (Γ i).left_side
    simpa only [min_eq_left (show i ≤ n from hi)] using he
  · intro i hi
    have he := (Γ i).right_side
    simpa only [min_eq_left (show i ≤ n from hi)] using he
  intro i hi
  have he : ∀ y, y = location M g₀ (min i n) + g₀ →
      ∀ Γ' : Frame σ P Q₀ τ M g₀ ε y,
      Marginal (Γ i).law Γ'.law univ (outside M g₀ (location M g₀ i)) (6*ε) ∧
      Marginal (Γ i).law Γ'.law (outside M g₀ (location M g₀ i)) univ (6*ε) := by
    rintro _ rfl Γ'
    have hr := h.move (location_mem h.radius h.gap (min_le_right i n)) (Γ i) Γ'
    simpa only [min_eq_left (show i ≤ n from hi.le)] using hr
  exact he _ (by rw [min_eq_left (show i+1 ≤ n from hi),min_eq_left (show i ≤ n from hi.le),
    location_succ]) (Γ (i+1))

theorem Slide.initial (Γ : Slide μ μ' M g₀ ε) :
    Marginal (Γ.law 0) μ' univ (Icc (-M) M) ε := by
  have hi := Γ.right 0 (Nat.zero_le _)
  rw [location_zero,sub_add_cancel] at hi
  exact hi.mono Subset.rfl (Icc_subset_Icc le_rfl (by linarith)) le_rfl

theorem Slide.final (Γ : Slide μ μ' M g₀ ε) (hM : 1 ≤ M) (hg : 0 < g₀) :
    Marginal (Γ.law (count M g₀)) μ (Icc (-M) M) univ (2*ε) :=
  (Γ.left _ le_rfl).mono (Icc_subset_Icc (by linarith) (location_end hM hg).1) Subset.rfl le_rfl

end
end KPZ.Jump
