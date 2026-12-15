module

public import KPZ.Gain.Decoder
public import KPZ.Grid

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open Response Response.Coordinates
open scoped ENNReal NNReal
noncomputable section

variable {n N M : ℕ} {K : Type} {s : ℝ≥0}

def combine (tag : ℤ → K) (u : Fin n × K → Input) (i : Fin n) (t : Tile) : Counts :=
  u (i,tag t.2) t

theorem combine_law (tag : ℤ → K) (n : ℕ) :
    MeasurePreserving (combine (n:=n) tag) (Measure.infinitePi fun _ => law)
      (Measure.infinitePi fun _ => law) := by
  let f : Fin n × Tile → (Fin n × K) × Tile := fun p => ((p.1,tag p.2.2),p.2)
  have hf : Function.Injective f := by
    intro p q h
    exact Prod.ext (congrArg (fun u => u.1.1) h) (congrArg (fun u : (Fin n × K) × Tile => u.2) h)
  have hp : MeasurePreserving (fun u : (Fin n × K) × Tile → Counts => fun i => u (f i))
      (Measure.infinitePi fun _ => unitLaw) (Measure.infinitePi fun _ => unitLaw) :=
    ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj hf⟩
  have h₁ : MeasurePreserving (MeasurableEquiv.curry (Fin n × K) Tile Counts).symm
      (Measure.infinitePi fun _ => law) (Measure.infinitePi fun _ => unitLaw) :=
    ⟨(MeasurableEquiv.curry _ _ _).symm.measurable,
      Measure.infinitePi_map_curry_symm (fun _ _ => unitLaw)⟩
  have h₂ : MeasurePreserving (MeasurableEquiv.curry (Fin n) Tile Counts)
      (Measure.infinitePi fun _ => unitLaw) (Measure.infinitePi fun _ => law) :=
    ⟨(MeasurableEquiv.curry _ _ _).measurable,Measure.infinitePi_map_curry (fun _ _ => unitLaw)⟩
  exact h₂.comp (hp.comp h₁)

theorem read_initial (s : ℝ≥0) :
    MeasurePreserving (fun u => read u 0 s) law (clocks s) := by
  simpa only [Intervals.duration,sub_zero,Real.toNNReal_coe] using read_law 0 s

namespace Decoder

variable (s : ℝ≥0) (d : Fin n × K → Decoder N) (tag : ℤ → K)

def render (x : Draw n N K) (i : Fin n) : Slice := read (combine tag (unpack d x) i) 0 s

theorem render_law [Fintype K] :
    MeasurePreserving (render s d tag) (Measure.infinitePi (measures d)) (grid s n) := by
  have h := (combine_law tag n).comp (unpack_law d)
  rw [Measure.infinitePi_eq_pi (fun _ : Fin n => law)] at h
  exact (measurePreserving_pi _ _ (f := fun _ => fun u => read u 0 s)
    (fun _ => read_initial s)).comp h

theorem render_box (x : Draw n N K) (i : Fin n) {B : Box} {k : K} (h : ∀ z ∈ B, tag z = k) :
    render s d tag x i B = read (unpack d x (i,k)) 0 s B := by
  apply local_read
  intro m _ _ z hz
  simp only [combine,h z hz]

theorem render_congr {x y : Draw n N K} {i : Fin n} {B : Box}
    (h : ∀ z ∈ B, split x (i,tag z) = split y (i,tag z)) :
    render s d tag x i B = render s d tag y i B := by
  apply local_read
  intro m _ _ z hz
  simp only [combine,unpack,h z hz]

end Decoder

end
end KPZ.Gain
