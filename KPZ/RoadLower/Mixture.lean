module

public import KPZ.RoadLower.Raise
public import KPZ.Activation.Events

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open Penalty Road Barrier ProbabilityTheory
open scoped Witness Classical

open Activation

variable {ι β : Type*} [Fintype ι] [Fintype β] {T : ι → Finset Point}
  {B₀ : ι → Set Inputs} {E₀ : ι → β → Set Inputs} {μ : β → ℝ}
  {S : Finset Point} {A G : Set Inputs}

theorem Rises.event (h : Rises S A) : Event (S : Set Point) A := by
  refine ⟨h.measurable,?_⟩
  intro ω η he
  exact propext ⟨h ω η (fun p hp => (he p hp).1.le),h η ω (fun p hp => (he p hp).1.ge)⟩

omit [Fintype ι] in
theorem rise_all (h : ∀ i, Rises (T i) (B₀ i)) (hs : ∀ i, T i ⊆ S) :
    Rises S (⋂ i, B₀ i) := by
  intro ω η he hω
  exact Set.mem_iInter.mpr fun i =>
    (h i).enlarge (hs i) ω η he (Set.mem_iInter.mp hω i)

theorem prob_all (h : ∀ i, Rises (T i) (B₀ i))
    (hd : Pairwise (fun i j => Disjoint (T i) (T j))) (Λ : ℕ) :
    (inputs Λ).real (⋂ i, B₀ i) = ∏ i, (inputs Λ).real (B₀ i) :=
  Event.prob_iInter (fun i => (h i).event) (fun i j hij => by simpa using hd hij) Λ

theorem weighted_test (Λ : ℕ) (hb : ∀ i, MeasurableSet (B₀ i)) (hg : MeasurableSet G)
    (v : ι → ℝ) (t : ℝ) :
    2*t*(∑ i, v i*(inputs Λ).real (B₀ i ∩ G)) ≤ (inputs Λ).real G +
      t^2 * ∑ i, ∑ j, v i*v j*(inputs Λ).real (B₀ i ∩ B₀ j) := by
  let H (ω : Inputs) := ∑ i, v i*ind (B₀ i ∩ G) ω
  let J (ω : Inputs) := ∑ i, ∑ j, v i*v j*ind (B₀ i ∩ B₀ j) ω
  have hu (i : ι) := ((unit_ind ((hb i).inter hg)).int Λ).const_mul (v i)
  have hv (i j : ι) := ((unit_ind ((hb i).inter (hb j))).int Λ).const_mul (v i*v j)
  have hv' (i : ι) : Integrable (fun ω => ∑ j, v i*v j*ind (B₀ i ∩ B₀ j) ω) (inputs Λ) :=
    integrable_finsetSum _ fun j _ => hv i j
  have hi : Integrable H (inputs Λ) := integrable_finsetSum _ fun i _ => hu i
  have hj : Integrable J (inputs Λ) := integrable_finsetSum _ fun i _ => hv' i
  have he (ω) : 2*t*H ω ≤ ind G ω + t^2*J ω := by
    let w := ∑ i, v i*ind (B₀ i) ω
    have ha : H ω = w*ind G ω := by
      simp only [H,w,Finset.sum_mul,ind_mul,Pi.mul_apply,mul_assoc]
    have hq : J ω = w^2 := by
      simp only [J,w,sq,Finset.sum_mul,Finset.mul_sum,ind_mul,Pi.mul_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hr : ind G ω ^ 2 = ind G ω := by rw [ind_eq]; split <;> norm_num
    rw [ha,hq]
    linarith only [sq_nonneg (t*w-ind G ω),hr]
  have hx := integral_mono (hi.const_mul (2*t))
    (((unit_ind hg).int Λ).add (hj.const_mul (t^2))) he
  simp only [Pi.add_apply] at hx
  rw [integral_const_mul,integral_add ((unit_ind hg).int Λ) (hj.const_mul _),
    integral_const_mul,integral_ind hg] at hx
  unfold H J at hx
  rw [integral_finsetSum _ (fun i _ => hu i),integral_finsetSum _ (fun i _ => hv' i)] at hx
  simp only [integral_finsetSum _ (fun j _ => hv _ j),integral_const_mul,
    integral_ind ((hb _).inter hg),integral_ind ((hb _).inter (hb _))] at hx
  exact hx

def pairMass (Λ : ℕ) (μ : β → ℝ) (E : β → Set Inputs) :=
  ∑ v, ∑ w, μ v/(inputs Λ).real (E v) * (μ w/(inputs Λ).real (E w)) *
    (inputs Λ).real (E v ∩ E w)

def ratio (Λ : ℕ) (μ : β → ℝ) (E : ι → β → Set Inputs) (v : ι → β) :=
  ∏ i, μ (v i)/(inputs Λ).real (E i (v i))

def jointly (E : ι → β → Set Inputs) (v : ι → β) := ⋂ i, E i (v i)

variable [DecidableEq ι]

theorem pair_product (Λ : ℕ) (μ : β → ℝ)
    (he : ∀ i v, Rises (T i) (E₀ i v))
    (hd : Pairwise (fun i j => Disjoint (T i) (T j))) :
    ∑ v, ∑ w, ratio Λ μ E₀ v * ratio Λ μ E₀ w *
      (inputs Λ).real (jointly E₀ v ∩ jointly E₀ w) =
    ∏ i, pairMass Λ μ (E₀ i) := by
  let f i v w := μ v/(inputs Λ).real (E₀ i v) * (μ w/(inputs Λ).real (E₀ i w)) *
    (inputs Λ).real (E₀ i v ∩ E₀ i w)
  have hh (v w : ι → β) : jointly E₀ v ∩ jointly E₀ w =
      ⋂ i, (E₀ i (v i) ∩ E₀ i (w i)) := by
    ext ω
    simp [jointly,forall_and]
  change _ = ∏ i, ∑ v, ∑ w, f i v w
  rw [Fintype.prod_sum (κ := fun _ : ι => β) (fun i v => ∑ w, f i v w)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.prod_sum (κ := fun _ : ι => β) (fun i => f i (v i))]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h (i : ι) : Rises (T i) (E₀ i (v i) ∩ E₀ i (w i)) :=
    ((he i (v i)).inter (he i (w i))).enlarge (by simp)
  rw [hh,prob_all h hd]
  simp only [ratio,f,Finset.prod_mul_distrib]

theorem mixture (Λ : ℕ) (hμ : ∀ v, 0 ≤ μ v)
    (he : ∀ i v, Rises (T i) (E₀ i v)) (hp : ∀ i v, 0 < (inputs Λ).real (E₀ i v))
    (hs : ∀ i, T i ⊆ S) (hd : Pairwise (fun i j => Disjoint (T i) (T j)))
    {U : (ι → β) → Set Inputs} (hu : ∀ v, MeasurableSet (U v)) (hg : MeasurableSet G)
    (h : ∀ v, ∀ ω ∈ U v, ∀ η ∈ jointly E₀ v, Raised S ω η → η ∈ G)
    (ha : 0 ≤ a) (hl : a ≤ ∑ v, (∏ i, μ (v i))*(inputs Λ).real (U v))
    (hb : 0 < b) (hm : ∏ i, pairMass Λ μ (E₀ i) ≤ b) :
    a^2 ≤ b*(inputs Λ).real G := by
  have hr (v : ι → β) : Rises S (jointly E₀ v) :=
    rise_all (fun i => he i (v i)) hs
  have h₁ : a ≤ ∑ v, ratio Λ μ E₀ v * (inputs Λ).real (jointly E₀ v ∩ G) := by
    refine hl.trans (Finset.sum_le_sum ?_)
    intro v _
    have h₂ : ratio Λ μ E₀ v * (inputs Λ).real (jointly E₀ v) = ∏ i, μ (v i) := by
      rw [jointly,prob_all (fun i => he i (v i)) hd,ratio,← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => div_mul_cancel₀ _ (hp i (v i)).ne'
    rw [← h₂,mul_assoc]
    exact mul_le_mul_of_nonneg_left (raise_prob Λ (hr v) (hu v) hg (h v))
      (Finset.prod_nonneg fun i _ => div_nonneg (hμ _) (hp i _).le)
  have h₂ := weighted_test Λ (fun v => (hr v).measurable) hg (ratio Λ μ E₀) (a/b)
  rw [pair_product Λ μ he hd] at h₂
  have h₃ := (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*(a/b))).trans
    (h₂.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (sq_nonneg _))))
  field_simp at h₃
  linarith only [h₃]

end
end KPZ.RoadLower
