module

public import KPZ.Response.CountableOrder
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Transport

open ProbabilityTheory

variable {X ι : Type} [MeasurableSpace X] {μ : Measure X} {f : ι → X → ℕ}

def Increasing (μ : Measure X) (f : ι → X → ℕ) (A : Set X) : Prop :=
  ∃ G : Set X, (∀ᵐ x ∂μ, x ∈ G) ∧
    ∀ x ∈ G, ∀ y ∈ G, (∀ i, f i x ≤ f i y) → x ∈ A → y ∈ A

def projection {J : Type} (f : ι → X → ℕ) (d : J → ι) (U : Set (J → ℕ)) : Set X :=
  {x | (fun j => f (d j) x) ∈ U}

theorem projection_measurable {J : Type} [Fintype J] (hf : ∀ i, Measurable (f i))
    (d : J → ι) (U : Set (J → ℕ)) : MeasurableSet (projection f d U) :=
  (show Measurable (fun x j => f (d j) x) from Measurable.of_eval fun j => hf (d j))
    (Set.to_countable U).measurableSet

theorem projection_increasing {J : Type} (μ : Measure X) (f : ι → X → ℕ) (d : J → ι)
    {U : Set (J → ℕ)} (hu : IsUpperSet U) : Increasing μ f (projection f d U) :=
  ⟨Set.univ,ae_of_all _ (fun _ => trivial),fun _ _ _ _ he hx => hu (fun j => he (d j)) hx⟩

def Associated (μ : Measure X) (f : ι → X → ℕ) : Prop :=
  ∀ (J : Type) [Fintype J] (d : J → ι) (U V : Set (J → ℕ)), IsUpperSet U → IsUpperSet V →
    μ.real (projection f d U) * μ.real (projection f d V) ≤
      μ.real (projection f d U ∩ projection f d V)

variable [Countable ι] [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
  [IsProbabilityMeasure μ] {A B : Set X}

private theorem extend (hf : ∀ i, Continuous (f i))
    (hm : MeasurableSet A) (ha : Increasing μ f A) (hb : MeasurableSet B)
    (h : ∀ (J : Type) [Fintype J] (d : J → ι) (U : Set (J → ℕ)), IsUpperSet U →
      μ (projection f d U) * μ B ≤ μ (projection f d U ∩ B)) :
    μ A * μ B ≤ μ (A ∩ B) := by
  classical
  obtain ⟨G,hg,hi⟩ := ha
  obtain ⟨N,hn,hnm,hnz⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  have hng : Nᶜ ⊆ G := fun x hx => by_contra fun h' => hx (hn h')
  have heq : μ A = μ (A ∩ Nᶜ) := by
    refine measure_congr ?_
    have he : ∀ᵐ x ∂μ, x ∉ N := ae_iff.mpr (by simpa)
    filter_upwards [he] with x hx using ⟨fun h => ⟨h,hx⟩,And.left⟩
  rw [heq,(hm.inter hnm.compl).measure_eq_iSup_isCompact μ]
  simp_rw [ENNReal.iSup_mul]
  refine iSup_le fun K => iSup_le fun hk => iSup_le fun hc => ?_
  let u := fun (I : Finset ι) => {v : I → ℕ | ∃ k ∈ K, ∀ i : I, f i.val k ≤ v i}
  let s := fun (I : Finset ι) => projection f (fun i : I => i.val) (u I) ∩ B
  have hanti : Antitone s := by
    rintro I J hij x ⟨⟨k,hk',he⟩,hx⟩
    exact ⟨⟨k,hk',fun i => he ⟨i.val,hij i.property⟩⟩,hx⟩
  have hmeas (I : Finset ι) : MeasurableSet (s I) :=
    (projection_measurable (fun i => (hf i).measurable) _ _).inter hb
  have hs : (⋂ I, s I) ≤ᵐ[μ] (A ∩ B) := by
    filter_upwards [hg] with x hx hx'
    have hfinite (I : Finset ι) :
        (K ∩ ⋂ i ∈ I, {k | f i k ≤ f i x}).Nonempty := by
      obtain ⟨⟨k,hk',he⟩,_⟩ := Set.mem_iInter.mp hx' I
      exact ⟨k,hk',Set.mem_biInter fun i hi => he ⟨i,hi⟩⟩
    obtain ⟨k,hk',he⟩ := hc.inter_iInter_nonempty _ (fun i =>
      isClosed_le (hf i) (continuous_const (y := f i x))) hfinite
    exact ⟨hi k (hng (hk hk').2) x hx (Set.mem_iInter.mp he) (hk hk').1,
      (Set.mem_iInter.mp hx' ∅).2⟩
  refine le_trans ?_ (measure_mono_ae hs)
  rw [hanti.measure_iInter (fun I => (hmeas I).nullMeasurableSet) ⟨∅,measure_ne_top _ _⟩]
  refine le_iInf fun I => ?_
  have hu : IsUpperSet (u I) := by
    rintro x y hxy ⟨k,hk',he⟩
    exact ⟨k,hk',fun i => (he i).trans (hxy i)⟩
  refine le_trans ?_ (h I (fun i : I => i.val) _ hu)
  gcongr
  exact fun x hx => ⟨x,hx,fun _ => le_rfl⟩

/-- Finite-dimensional association extends to measurable increasing events. -/
theorem Associated.harris (h : Associated μ f) (hf : ∀ i, Continuous (f i))
    (hm : MeasurableSet A) (ha : Increasing μ f A) (hn : MeasurableSet B)
    (hb : Increasing μ f B) : μ A * μ B ≤ μ (A ∩ B) := by
  refine extend hf hm ha hn fun J _ d U hu => ?_
  rw [mul_comm,Set.inter_comm]
  refine extend hf hn hb (projection_measurable (fun i => (hf i).measurable) d U)
    fun K _ d' V hv => ?_
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _))
    (measure_ne_top _ _),ENNReal.toReal_mul]
  have hu' : IsUpperSet ((fun (v : K ⊕ J → ℕ) j => v (.inr j)) ⁻¹' U) :=
    hu.preimage (fun _ _ hxy j => hxy (.inr j))
  have hv' : IsUpperSet ((fun (v : K ⊕ J → ℕ) k => v (.inl k)) ⁻¹' V) :=
    hv.preimage (fun _ _ hxy k => hxy (.inl k))
  exact h _ (Sum.elim d' d) _ _ hv' hu'

theorem Associated.conditional (h : Associated μ f) (hf : ∀ i, Continuous (f i))
    (hm : MeasurableSet A) (ha : Increasing μ f A) (hp : μ A ≠ 0) :
    Dominates ⟨μ,inferInstance⟩ ⟨ProbabilityTheory.cond μ A,cond_isProbabilityMeasure hp⟩ f := by
  intro J _ d U hu
  let B := projection f d U
  change μ.real B ≤ (ProbabilityTheory.cond μ A).real B
  have ht := h.harris hf hm ha (projection_measurable (fun i => (hf i).measurable) d U)
    (projection_increasing μ f d hu)
  let := cond_isProbabilityMeasure hp
  rw [Measure.real,Measure.real,ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _),
    cond_apply hm]
  calc
    μ B = (μ A)⁻¹ * (μ A * μ B) := (ENNReal.inv_mul_cancel_left hp (measure_ne_top _ _)).symm
    _ ≤ _ := by gcongr

end Transport

end Response

end
end KPZ
