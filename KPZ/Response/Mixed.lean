module

public import KPZ.Response.Gumbel
public import KPZ.Response.Offers

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I : Finset ℤ} {R : ℕ} {ε τ : ℝ} {s t : ℤ}

theorem abs_integral_bounded {f : Ω → ℝ} (h : ∀ x, |f x| ≤ ε) :
    |∫ x, f x ∂μ| ≤ ε := by
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le_const (C := ε) ?_)
  · rw [probReal_univ,mul_one]
  · exact ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (h x)

theorem max_difference {f g : ℤ → ℝ} (hI : I.Nonempty)
    (h : ∀ i ∈ I, |f i - g i| ≤ ε) : |I.sup' hI f - I.sup' hI g| ≤ ε := by
  obtain ⟨i,hi,hf⟩ := Finset.exists_mem_eq_sup' hI f
  obtain ⟨j,hj,hg⟩ := Finset.exists_mem_eq_sup' hI g
  have h₁ := Finset.le_sup' f hj
  have h₂ := Finset.le_sup' g hi
  rw [abs_le]
  constructor
  · linarith [(abs_le.mp (h j hj)).1]
  · linarith [(abs_le.mp (h i hi)).2]

theorem memLp_pricedMax {F : ℤ → Ω → ℝ} {p : ℝ≥0∞} (hF : ∀ i, MemLp (F i) p μ)
    (hI : I.Nonempty) (f : ℤ → ℝ) : MemLp (pricedMax F I hI f) p μ := by
  induction I using Finset.induction_on with
  | empty => simp at hI
  | @insert i I hi ih =>
    have h := (hF i).add (memLp_const (f i))
    unfold pricedMax
    rcases I.eq_empty_or_nonempty with rfl|hI'
    · change MemLp (fun x => ({i} : Finset ℤ).sup' (Finset.singleton_nonempty i)
        (fun j => F j x + f j)) p μ
      simp only [Finset.sup'_singleton]
      exact h
    · simp only [Finset.sup'_insert hI']
      exact h.sup (ih hI')

/-- The estimate (sq-mixed) on one window with unscaled heights.  The
indexed family `z` allows repeated observation sites. -/
def MixedAt (P : Measure Heights) (R : ℕ) (ε : ℝ) : Prop :=
  ∀ s t : ℤ, s ∈ window 0 R → t ∈ window 0 R → s ≤ t →
    ∀ (I : Finset ℤ) (hI : I.Nonempty) (z : ℤ → ℤ),
      (∀ i ∈ I, z i ∈ window 0 R ∧ z i ≤ s) → ∀ f : ℤ → ℝ,
      |∫ x, (pricedMax (walk ∘ z) I hI f x - walk s x) *
        (walk t x - walk s x) ∂P| ≤ ε

variable {P : Measure Heights} [IsProbabilityMeasure P]

theorem MixedAt.difference (h : MixedAt P R ε) (h₂ : ∀ i, MemLp (walk i) 2 P)
    (hs : s ∈ window 0 R) (ht : t ∈ window 0 R) (hst : s ≤ t)
    (hI : I.Nonempty) {z : ℤ → ℤ} (hz : ∀ i ∈ I, z i ∈ window 0 R ∧ z i ≤ s)
    (f g : ℤ → ℝ) :
    |∫ x, (pricedMax (walk ∘ z) I hI f x - pricedMax (walk ∘ z) I hI g x) *
      (walk t x - walk s x) ∂P| ≤ 2*ε := by
  let F := fun p x => (pricedMax (walk ∘ z) I hI p x - walk s x) * (walk t x - walk s x)
  have hi (p : ℤ → ℝ) : Integrable (F p) P :=
    ((memLp_pricedMax (F := walk ∘ z) (fun i => h₂ _) hI p).sub (h₂ s)).integrable_mul
      ((h₂ t).sub (h₂ s))
  have he (x : Heights) :
      (pricedMax (walk ∘ z) I hI f x - pricedMax (walk ∘ z) I hI g x) *
        (walk t x - walk s x) = F f x - F g x := by unfold F; ring
  simp_rw [he]
  rw [integral_sub (hi f) (hi g),two_mul]
  exact (abs_sub _ _).trans (add_le_add (h s t hs ht hst I hI z hz f) (h s t hs ht hst I hI z hz g))

def smoothPrice (τ : ℝ) (I : Finset ℤ) (z : ℤ → ℤ) (f : ℤ → ℝ) (x : Heights) :=
  softMax τ I (fun i => walk (z i) x + f i)

private theorem measurable_perturb_pair (τ : ℝ) (hI : I.Nonempty) (z : ℤ → ℤ) (f : ℤ → ℝ) :
    Measurable (fun pair : Heights × Heights =>
      perturbed τ hI (fun i => walk (z i) pair.1 + f i) pair.2) := by
  have h := Finset.measurable_sup' hI (f := fun i (p : Heights × Heights) =>
    walk (z i) p.1 + f i + τ*p.2 i) (fun _ _ => by fun_prop)
  convert h using 1
  funext x
  simp only [perturbed,Finset.sup'_apply]

/-- A difference of two smooth maxima inherits (sq-mixed).  The common
mean of the Gumbel rewards cancels. -/
theorem MixedAt.smooth_difference (h : MixedAt P R ε) (h₂ : ∀ i, MemLp (walk i) 2 P)
    (hs : s ∈ window 0 R) (ht : t ∈ window 0 R) (hst : s ≤ t) (hτ : 0 < τ)
    (hI : I.Nonempty) {z : ℤ → ℤ} (hz : ∀ i ∈ I, z i ∈ window 0 R ∧ z i ≤ s)
    (f g : ℤ → ℝ) :
    |∫ x, (smoothPrice τ I z f x - smoothPrice τ I z g x) *
      (walk t x - walk s x) ∂P| ≤ 2*ε := by
  let Δ := fun x => walk t x - walk s x
  let M := fun (r : ℤ → ℝ) x => perturbed τ hI (fun i => walk (z i) x + r i)
  let Y := fun p : Heights × Heights => (M f p.1 p.2 - M g p.1 p.2)*Δ p.1
  have hm : Measurable Y :=
    ((measurable_perturb_pair τ hI z f).sub (measurable_perturb_pair τ hI z g)).mul
      (((measurable_walk t).sub (measurable_walk s)).comp measurable_fst)
  have hΔ : Integrable Δ P := ((h₂ t).sub (h₂ s)).integrable (by norm_num)
  let C := I.sup' hI (fun i => |f i - g i|)
  have hi : Integrable Y (P.prod shocks) := by
    apply (((hΔ.abs.comp_fst shocks).const_mul C).mono' hm.aestronglyMeasurable)
    filter_upwards with p
    dsimp only [Y,Function.comp_apply]
    rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply max_difference hI
    intro i hi
    simp only [add_sub_add_right_eq_sub,add_sub_add_left_eq_sub]
    exact Finset.le_sup' (fun i => |f i - g i|) hi
  have hx (x : Heights) : (smoothPrice τ I z f x - smoothPrice τ I z g x)*Δ x =
      ∫ y, Y (x,y) ∂shocks := by
    have hu (r : ℤ → ℝ) : Integrable (M r x) shocks := integrable_perturbed hτ hI _
    dsimp only [Y]
    rw [integral_mul_const,integral_sub (hu f) (hu g)]
    unfold M smoothPrice
    rw [integral_perturbed hτ,integral_perturbed hτ,add_sub_add_right_eq_sub]
  have he (r : ℤ → ℝ) (x y : Heights) : M r x y =
      pricedMax (walk ∘ z) I hI (fun i => r i + τ*y i) x := by
    simp only [M,perturbed,pricedMax,Function.comp_apply,add_assoc]
  change |∫ x, (smoothPrice τ I z f x - smoothPrice τ I z g x)*Δ x ∂P| ≤ _
  simp_rw [hx]
  rw [← integral_prod Y hi,integral_prod_symm Y hi]
  apply abs_integral_bounded
  intro y
  simp only [Y,he]
  exact h.difference h₂ hs ht hst hI hz _ _

end Response

end
end KPZ
