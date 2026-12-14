module

public import KPZ.Road.Bit

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road ProbabilityTheory
open scoped Classical

def Uses {α : Type*} (S : Set Point) (F : Inputs → α) : Prop :=
  ∀ ω η, (∀ p ∈ S, Agree ω η p) → F ω = F η

abbrev View (S : Set Point) := (S → Bool) × (S → ℕ → ℝ)

def view (S : Set Point) (ω : Inputs) : View S :=
  (fun p => ω.1 p.val.1 p.val.2,fun p => ω.2 p.val)

@[fun_prop] theorem measurable_view (S : Set Point) : Measurable (view S) := by
  unfold view
  fun_prop

def combine (S : Set Point) (q : View S × View Sᶜ) : Inputs :=
  (fun j x => if h : (j,x) ∈ S then q.1.1 ⟨(j,x),h⟩ else q.2.1 ⟨(j,x),h⟩,
    fun p => if h : p ∈ S then q.1.2 ⟨p,h⟩ else q.2.2 ⟨p,h⟩)

@[fun_prop] theorem measurable_combine (S : Set Point) : Measurable (combine S) := by
  refine Measurable.prodMk (Measurable.of_eval fun j => Measurable.of_eval fun x => ?_)
    (Measurable.of_eval fun p => ?_)
  · split <;> fun_prop
  · split <;> fun_prop

def fill (S : Set Point) (ω η : Inputs) : Inputs :=
  combine S (view S ω,view Sᶜ η)

theorem fill_eq (S : Set Point) (ω η : Inputs) :
    fill S ω η =
      (fun j x => if (j,x) ∈ S then ω.1 j x else η.1 j x,
        fun p => if p ∈ S then ω.2 p else η.2 p) := by
  simp [fill,combine,view]

@[simp] theorem fill_self (S : Set Point) (ω : Inputs) : fill S ω ω = ω := by
  simp [fill_eq]

variable {S T : Set Point} {p : Point} {α β : Type*} {F : Inputs → α} {G : Inputs → β}

theorem fill_inside (hp : p ∈ S) (ω η : Inputs) : Agree (fill S ω η) ω p := by
  simp [Agree,fill_eq,hp]

theorem fill_outside (hp : p ∉ S) (ω η : Inputs) : Agree (fill S ω η) η p := by
  simp [Agree,fill_eq,hp]

theorem regions_independent (Λ : ℕ) (h : Disjoint S T) :
    IndepFun (view S) (view T) (inputs Λ) := by
  have h₁ := (world_independent Λ).indepFun_set S T h (fun _ => by fun_prop)
  have h₂ := (iIndepFun_infinitePi (P := fun _ : Point =>
    Measure.infinitePi (fun _ : ℕ => uniform)) (X := fun _ y => y)
    (fun _ => measurable_id)).indepFun_set S T h (fun _ => by fun_prop)
  exact independent_products h₁ h₂ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

theorem fill_law (Λ : ℕ) (S : Set Point) :
    MeasurePreserving (Function.uncurry (fill S)) ((inputs Λ).prod (inputs Λ)) (inputs Λ) := by
  have hp := (measurable_view S).prodMap (measurable_view Sᶜ)
  have hi := regions_independent Λ (disjoint_compl_right (a := S))
  refine ⟨(measurable_combine S).comp hp,?_⟩
  change Measure.map (combine S ∘ Prod.map (view S) (view Sᶜ)) _ = _
  rw [← Measure.map_map (measurable_combine S) hp,
    ← Measure.map_prod_map _ _ (measurable_view S) (measurable_view Sᶜ),
    ← hi.map_prod_eq_prod_map_map (measurable_view _).aemeasurable (measurable_view _).aemeasurable,
    Measure.map_map (measurable_combine S) ((measurable_view S).prodMk (measurable_view Sᶜ))]
  have he : combine S ∘ (fun ω => (view S ω,view Sᶜ ω)) = id := funext (fill_self S)
  rw [he,Measure.map_id]

theorem Uses.mono (h : Uses S F) (hs : S ⊆ T) : Uses T F :=
  fun ω η hh => h ω η fun p hp => hh p (hs hp)

theorem Uses.comp (h : Uses S F) (f : α → β) : Uses S (f ∘ F) :=
  fun ω η hh => congrArg f (h ω η hh)

theorem Uses.pair (h : Uses S F) (h' : Uses S G) : Uses S (fun ω => (F ω,G ω)) :=
  fun ω η hh => Prod.ext (h ω η hh) (h' ω η hh)

theorem Uses.fill (h : Uses S F) (ω η : Inputs) : F (Local.fill S ω η) = F ω :=
  h _ _ fun _ hp => fill_inside hp _ _

theorem Uses.factor [MeasurableSpace α] (h : Uses S F) (hm : Measurable F) :
    ∃ f : View S → α, Measurable f ∧ F = f ∘ view S := by
  let η : Inputs := (fun _ _ => false,fun _ _ => 0)
  exact ⟨fun q => F (combine S (q,view Sᶜ η)),
    hm.comp ((measurable_combine S).comp (measurable_id.prodMk measurable_const)),
    funext fun ω => (h.fill ω η).symm⟩

theorem Uses.independent [MeasurableSpace α] [MeasurableSpace β] (h : Uses S F) (h' : Uses T G)
    (hf : Measurable F) (hg : Measurable G) (hst : Disjoint S T) (Λ : ℕ) :
    IndepFun F G (inputs Λ) := by
  obtain ⟨f,hf',rfl⟩ := h.factor hf
  obtain ⟨g,hg',rfl⟩ := h'.factor hg
  exact (regions_independent Λ hst).comp hf' hg'

end
end KPZ.Local
