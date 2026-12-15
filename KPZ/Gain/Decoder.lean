module

public import KPZ.Gain.Rows
public import KPZ.Response.LocalCondition

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open Response Response.Coordinates
open scoped ENNReal NNReal
noncomputable section

variable {n N M : ℕ} {K : Type} {s : ℝ≥0}

structure Decoder (N : ℕ) where
  label : Input → Fin N
  measurable : Measurable label
  sample : Fin N × unitInterval → Input
  dist : MeasurePreserving sample ((law.map label).prod volume) law
  agrees : ∀ᵐ p ∂(law.map label).prod volume, label (sample p) = p.1

theorem decoder {f : Input → Fin N} (hf : Measurable f) :
    ∃ d : Decoder N, d.label = f := by
  let ρ := law.map (fun x => (f x,x))
  have hm : MeasurePreserving (fun x => (f x,x)) law ρ := ⟨hf.prodMk measurable_id,rfl⟩
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  have hf₁ : ρ.fst = law.map f := Measure.fst_map_prodMk₀ hf.aemeasurable aemeasurable_id
  have hf₂ : ρ.snd = law := by
    change (law.map (fun x => (f x,id x))).snd = law
    rw [Measure.snd_map_prodMk₀ hf.aemeasurable aemeasurable_id, Measure.map_id]
  have ha : ∀ᵐ p ∂ρ, f p.2 = p.1 := by
    change ∀ᵐ p ∂law.map (fun x => (f x,x)), f p.2 = p.1
    exact (ae_map_iff (hf.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst)).mpr (ae_of_all _ fun _ => rfl)
  obtain ⟨g,hg⟩ := Transport.realization ρ
  rw [hf₁] at hg
  have hx : MeasurePreserving Prod.snd ρ law := ⟨measurable_snd,hf₂⟩
  exact ⟨⟨f,hf,g,hx.comp hg,hg.quasiMeasurePreserving.ae ha⟩,rfl⟩

namespace Decoder

def mass (d : Decoder N) := law.map d.label

instance (d : Decoder N) : IsProbabilityMeasure d.mass :=
  (Measure.isProbabilityMeasure_map_iff d.measurable.aemeasurable).mpr inferInstance

def Data (N : ℕ) : Coord n K → Type
  | .inl _ => Fin N
  | .inr _ => unitInterval

instance dataSpace (j : Coord n K) : MeasurableSpace (Data N j) := by
  cases j
  · exact inferInstanceAs (MeasurableSpace (Fin N))
  · exact inferInstanceAs (MeasurableSpace unitInterval)

variable (d : Fin n × K → Decoder N)

def measures : ∀ j : Coord n K, Measure (Data N j)
  | .inl b => (d b).mass
  | .inr _ => volume (α := unitInterval)

instance (j : Coord n K) : IsProbabilityMeasure (measures d j) := by
  cases j
  · exact inferInstanceAs (IsProbabilityMeasure (mass (d _)))
  · exact inferInstanceAs (IsProbabilityMeasure (volume (α := unitInterval)))

instance dataFinite (b : Fin n × K) : Fintype (Data N (.inl b)) :=
  inferInstanceAs (Fintype (Fin N))

instance dataSingleton (b : Fin n × K) : MeasurableSingletonClass (Data N (.inl b)) :=
  inferInstanceAs (MeasurableSingletonClass (Fin N))

abbrev Draw (n N : ℕ) (K : Type) := ∀ j : Coord n K, Data N j

def split (x : Draw n N K) (b : Fin n × K) : Fin N × unitInterval :=
  (x (.inl b),x (.inr b))

def unpack (x : Draw n N K) (b : Fin n × K) := (d b).sample (split x b)

variable [Fintype K]

theorem split_law : MeasurePreserving split (Measure.infinitePi (measures d))
    (Measure.pi fun b => (d b).mass.prod volume) := by
  rw [Measure.infinitePi_eq_pi]
  have h := measurePreserving_arrowProdEquivProdArrow (Fin N) unitInterval (Fin n × K)
    (fun b => (d b).mass) (fun _ => volume)
  exact (h.symm _).comp (measurePreserving_sumPiEquivProdPi (measures d))

theorem unpack_law : MeasurePreserving (unpack d) (Measure.infinitePi (measures d))
    (Measure.infinitePi fun _ => law) := by
  rw [Measure.infinitePi_eq_pi (fun _ : Fin n × K => law)]
  exact (measurePreserving_pi _ _ (f := fun b => (d b).sample) (fun b => (d b).dist)).comp
    (split_law d)

theorem unpack_agrees : ∀ᵐ x ∂Measure.infinitePi (measures d),
    ∀ b, (d b).label (unpack d x b) = x (.inl b) := by
  apply (split_law d).quasiMeasurePreserving.ae
    (p := fun u => ∀ b, (d b).label ((d b).sample (u b)) = (u b).1)
  rw [← Measure.infinitePi_eq_pi]
  exact ae_all_iff.mpr fun b =>
    (measurePreserving_eval_infinitePi (fun c => (d c).mass.prod volume) b).quasiMeasurePreserving.ae
      (p := fun y => (d b).label ((d b).sample y) = y.1) (d b).agrees

end Decoder

end
end KPZ.Gain
