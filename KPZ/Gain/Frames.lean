module

public import KPZ.Gain.Assembly
public import KPZ.Gain.Translations
public import KPZ.Centered.Adjusted

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open Response Response.Coordinates
open scoped ENNReal NNReal
noncomputable section

variable {n N M : ℕ} {K : Type} {s : ℝ≥0}

open Barrier Fields Calibration

variable {ω ν : Sample n} {z x y : ℤ}

def move (z : ℤ) (ω : Sample n) : Sample n := fun i => relabel (Equiv.addRight z) (ω i)

theorem move_law (s : ℝ≥0) (n : ℕ) (z : ℤ) :
    MeasurePreserving (move z) (grid s n) (grid s n) :=
  measurePreserving_pi _ _ (f := fun _ => relabel (Equiv.addRight z))
    (fun _ => relabel_clocks _ _)

theorem slab_move (ω : Sample n) (z : ℤ) :
    slab 0 n (move z ω) = relabel (Equiv.addRight z) (collapse ω) := by
  funext B
  rw [slab, Nat.sub_zero, part_self]
  simp only [collapse,slices,move,relabel,List.map_flatten,List.map_ofFn,Function.comp_def]

def value (s : ℝ≥0) (ω : Sample n) : ℝ := Q0 (n*s) 0 0 (slab 0 n ω) / beta s

theorem value_move (s : ℝ≥0) (m : ℕ) (ω : Sample n) :
    value s (move (column s m) ω) = translated s (n*s) m (collapse ω) := by
  simp [value,slab_move,translated,Q0,score0,score_shift]

namespace Decoder

open CurvatureVariance.Infra.Entropy

variable (s : ℝ≥0) (d : Fin n × K → Decoder N) (tag : ℤ → K)

def frame (m : ℕ) (x : Draw n N K) := move (column s m) (render s d tag x)

def score (m : Fin M) (x : Draw n N K) := value s (frame s d tag m x)

variable [Fintype K]

theorem frame_law (m : ℕ) :
    MeasurePreserving (frame s d tag m) (Measure.infinitePi (measures d)) (grid s n) :=
  (move_law _ _ _).comp (render_law s d tag)

theorem collapse_law :
    MeasurePreserving (collapse ∘ render s d tag) (Measure.infinitePi (measures d)) (clocks (n*s)) :=
  (collapse_grid s n).comp (render_law s d tag)

theorem measurable_score (m : Fin M) : Measurable (score s d tag m) := by
  unfold score frame
  simp only [value_move]
  exact (measurable_translated _ _ _).comp (collapse_law s d tag).measurable

theorem score_memLp (m : Fin M) :
    MemLp (score s d tag m) 2 (Measure.infinitePi (measures d)) := by
  unfold score frame
  simp only [value_move]
  exact (translated_square _ _ _).comp_measurePreserving (collapse_law s d tag)

theorem variance_across (M : ℕ) :
    variance (across (score (M:=M) s d tag)) (Measure.infinitePi (measures d)) =
      variance (spatialAverage s (n*s) M) (clocks (n*s)) := by
  have he : across (score (M:=M) s d tag) = spatialAverage s (n*s) M ∘ collapse ∘ render s d tag := by
    funext x
    simp only [across, score, frame, value_move, Function.comp_apply, spatialAverage]
  rw [he]
  rw [← variance_map (measurable_spatialAverage _ _ _).aemeasurable
    (collapse_law s d tag).measurable.aemeasurable,(collapse_law s d tag).map_eq]

end Decoder

end
end KPZ.Gain
