module

public import KPZ.Geodesics.Laws.Theorem
public import KPZ.Comparison.Motion.Compact

@[expose] public section

namespace KPZ.Slabs

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open Fields Calibration Intervals Geodesics Intrinsic KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

abbrev Time := Set.Ioi (0:ℝ)

variable {t u : Time} {F : Passage} {η : ℝ} {ν : FieldLaw} {n k : ℕ}
  {r : ℕ → ℝ≥0} {T : ℝ≥0}

def stretch (t : Time) : C(R4up,R4up) :=
  ⟨fun z => ⟨(z.1.1,t.val*z.1.2.1,z.1.2.2.1,t.val*z.1.2.2.2),
    mul_lt_mul_of_pos_left z.2 t.2⟩,by fun_prop⟩

def dilate (t : Time) (F : Passage) := F.comp (stretch t)

def window (m : ℕ) (t : Time) (F : Passage) := Free.window m (dilate t F)

def maximum (t : Time) (F : Passage) := Free.maximum (dilate t F)

@[fun_prop] theorem continuous_dilate :
    Continuous (fun z : Time × Passage => dilate z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (Time × Passage) × R4up => z.1.2 (stretch z.1.1 z.2))
  exact continuous_fst.snd.eval (by unfold stretch; simp only [ContinuousMap.coe_mk]; fun_prop)

@[fun_prop] theorem continuous_window (m : ℕ) :
    Continuous (fun z : Time × Passage => window m z.1 z.2) :=
  (Free.continuous_window m).comp continuous_dilate

@[fun_prop] theorem measurable_maximum (t : Time) : Measurable (maximum t) :=
  Free.measurable_maximum.comp (continuous_dilate.comp
    (continuous_const.prodMk continuous_id)).measurable

theorem windows (h : Free.Coercive η F) (hη : 0 < η) (t : Time) :
    ∀ᶠ m in atTop, window m t F = maximum t F := by
  obtain ⟨y,hy⟩ := h.attained hη t.property 0
  have hb (z : ℝ) : Free.terminal (dilate t F) z ≤ Free.terminal (dilate t F) y := by
    simpa [Free.terminal,dilate,stretch,fieldAt] using hy z
  unfold window maximum
  rw [Free.maximum_eq hb (x:=y) rfl]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |y|] with m hm
  exact Free.window_eq hb rfl hm

theorem dilate_field (w a : ℝ) (ρ : Timeline) (ht : (n:ℝ)*t = k) :
    dilate t (field n w a ρ) = field k w a ρ := by
  ext z
  simp only [dilate,stretch,field,ContinuousMap.comp_apply,ContinuousMap.coe_mk,Interpolation.scale]
  simp only [← mul_assoc,ht]

end
end KPZ.Slabs
