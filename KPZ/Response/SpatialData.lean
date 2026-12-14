module

public import KPZ.Response.LocalGain
public import KPZ.Response.IndependentProducts
public import KPZ.Independence

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory

section

variable {Ω Λ A B C D : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
  {μ : Measure Ω} {ν : Measure Λ} {U : Ω → A} {V : Ω → B} {X : Ω → C} {Y : Ω → D}

def Determined (μ : Measure Ω) (U : Ω → A) (X : Ω → C) : Prop :=
  ∃ f : A → C, Measurable f ∧ X =ᵐ[μ] f ∘ U

theorem Determined.independent (hX : Determined μ U X) (hY : Determined μ V Y)
    (h : IndepFun U V μ) : IndepFun X Y μ := by
  obtain ⟨f,hf,hx⟩ := hX
  obtain ⟨g,hg,hy⟩ := hY
  exact (h.comp hf hg).congr hx.symm hy.symm

theorem Determined.pair (hX : Determined μ U X) (hY : Determined μ U Y) :
    Determined μ U (fun ω => (X ω,Y ω)) := by
  obtain ⟨f,hf,hx⟩ := hX
  obtain ⟨g,hg,hy⟩ := hY
  exact ⟨_,hf.prodMk hg,hx.prodMk hy⟩

theorem Determined.sub {X Y : Ω → ℝ} (hX : Determined μ U X) (hY : Determined μ U Y) :
    Determined μ U (X-Y) := by
  obtain ⟨f,hf,hx⟩ := hX
  obtain ⟨g,hg,hy⟩ := hY
  exact ⟨f-g,hf.sub hg,hx.sub hy⟩

theorem Determined.comp (hX : Determined μ U X) {φ : Λ → Ω} (hφ : MeasurePreserving φ ν μ)
    {W : Λ → B} {g : B → A} (hg : Measurable g) (he : U ∘ φ = g ∘ W) :
    Determined ν W (X ∘ φ) := by
  obtain ⟨f,hf,hx⟩ := hX
  refine ⟨f ∘ g,hf.comp hg,?_⟩
  have hs := hφ.quasiMeasurePreserving.ae_eq_comp hx
  rw [Function.comp_assoc,he] at hs
  exact hs

end

def edges (i : ℤ) (R : ℕ) : Box := Finset.Ioc (i-R) (i+R)

@[simp] theorem mem_edges {i j : ℤ} {R : ℕ} :
    j ∈ edges i R ↔ i-R < j ∧ j ≤ i+R := Finset.mem_Ioc

def mask (E : Box) (x : Heights) (i : ℤ) := if i ∈ E then x i else 0

@[fun_prop] theorem measurable_mask (E : Box) : Measurable (mask E) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i ∈ E <;> simp only [mask,h,ite_true,ite_false] <;> fun_prop

theorem mask_independent (V : ℝ≥0) {E F : Box} (h : Disjoint E F) :
    IndepFun (mask E) (mask F) (walkLaw V) := by
  let extend (S : Box) (x : S → ℝ) (i : ℤ) := if hi : i ∈ S then x ⟨i,hi⟩ else 0
  have hm (S : Box) : Measurable (extend S) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ S
    · simp only [extend,dite_eq_left hi]
      exact measurable_pi_apply _
    · simp only [extend,dite_eq_right hi]
      exact measurable_const
  have he (S : Box) : mask S = extend S ∘ (fun x : Heights => fun i : S => x i) := by
    funext x i
    by_cases hi : i ∈ S <;> simp [mask,extend,hi]
  rw [he E,he F]
  exact ((walk_independent V).indepFun_finset E F h (fun i => measurable_pi_apply i)).comp
    (hm E) (hm F)

def data (E C : Box) : Heights × Slice → Heights × History :=
  Prod.map (mask E) (fun ω => ω C)

@[fun_prop] theorem measurable_data (E C : Box) : Measurable (data E C) :=
  (measurable_mask E).prodMap (measurable_pi_apply C)

theorem data_independent (V t : ℝ≥0) {E F C D : Box} (he : Disjoint E F) (hc : Disjoint C D) :
    IndepFun (data E C) (data F D) (sampleLaw V t) :=
  independent_products (mask_independent V he) (clocks_indep hc t)
    (measurable_mask E) (measurable_mask F) (measurable_pi_apply C) (measurable_pi_apply D)

abbrev SamplePair := (Heights × Slice) × Slice

abbrev doubleLaw (V t : ℝ≥0) := (sampleLaw V t).prod (clocks t)

def bothData (E C : Box) : SamplePair → (Heights × History) × History :=
  Prod.map (data E C) (fun ω => ω C)

theorem bothData_independent (V t : ℝ≥0) {E F C D : Box} (he : Disjoint E F) (hc : Disjoint C D) :
    IndepFun (bothData E C) (bothData F D) (doubleLaw V t) :=
  independent_products (data_independent V t he hc) (clocks_indep hc t)
    (measurable_data E C) (measurable_data F D) (measurable_pi_apply C) (measurable_pi_apply D)

def combine (p : SamplePair) := (p.1.1,join (p.1.2,p.2))

theorem combine_law (V t : ℝ≥0) :
    MeasurePreserving combine (doubleLaw V t) (sampleLaw V (t+t)) :=
  ((MeasurePreserving.id (walkLaw V)).prod (join_clocks t t)).comp
    (measurePreserving_prodAssoc _ _ _)

variable {V t : ℝ≥0} {E C : Box} {X : Heights × Slice → ℝ}

theorem Determined.first (h : Determined (sampleLaw V t) (data E C) X) :
    Determined (doubleLaw V t) (bothData E C) (X ∘ Prod.fst) :=
  h.comp measurePreserving_fst measurable_fst rfl

theorem Determined.combine (h : Determined (sampleLaw V (t+t)) (data E C) X) :
    Determined (doubleLaw V t) (bothData E C) (X ∘ Response.combine) := by
  have hm : Measurable (fun p : (Heights × History) × History => (p.1.1,p.1.2 ++ p.2)) := by
    have ha : Measurable (fun p : History × History => p.1 ++ p.2) := .of_discrete
    exact measurable_fst.fst.prodMk (ha.comp (measurable_fst.snd.prodMk measurable_snd))
  exact h.comp (combine_law V t) hm rfl

end Response

end
end KPZ
