module

public import KPZ.EnvelopeBoxes.Dense

@[expose] public section

namespace KPZ.EnvelopeBoxes

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier PressureBlocks BoxBounds Intervals
noncomputable section

variable {t : ℝ≥0} {m D u s a : ℝ} {x y : ℤ}

open ClockPath
variable {w : ℝ → Slice} {b L T r : ℝ} {B : Box} {A : Set ℝ}

def costs (A : Set ℝ) (T r m s : ℝ) (B : Box) (w : ℝ → Slice) : Set ℝ :=
  insert 0 {z | ∃ a ∈ A, ∃ b ∈ A, ∃ x y : ℤ,
    Pair T r m s B a b x y ∧ z = BoxBounds.Z w a b x y}

/-- Supremum over the prescribed real time intervals in the box. -/
def supremum (T r m s : ℝ) (B : Box) (w : ℝ → Slice) :=
  sSup (costs univ T r m s B w)

theorem costs_le (hr : 0 ≤ r) :
    sSup (costs A T r m s B w) ≤ L ↔ 0 ≤ L ∧
    ∀ a ∈ A, ∀ b ∈ A, ∀ x y, Pair T r m s B a b x y → BoxBounds.Z w a b x y ≤ L := by
  have hb : BddAbove (costs A T r m s B w) := by
    refine ⟨speed*(2*r),?_⟩
    rintro _ (rfl|⟨a,_,b,_,x,y,h,rfl⟩)
    · exact mul_nonneg speed_pos.le (by positivity)
    exact (Z_le w h.2.2.2.1 x y).trans
      (mul_le_mul_of_nonneg_left h.2.2.2.2.2.1 speed_pos.le)
  rw [csSup_le_iff hb ⟨0,Set.mem_insert _ _⟩]
  constructor
  · exact fun h => ⟨h _ (Set.mem_insert _ _),
      fun a ha b hb x y hp => h _ (Or.inr ⟨a,ha,b,hb,x,y,hp,rfl⟩)⟩
  rintro ⟨h₀,h⟩ _ (rfl|⟨a,ha,b,hb,x,y,hp,rfl⟩)
  · exact h₀
  exact h _ ha _ hb x y hp

theorem supremum_le (hr : 0 ≤ r) :
    supremum T r m s B w ≤ L ↔ 0 ≤ L ∧ AllBound T r m s B w L := by
  simp only [supremum,costs_le hr,mem_univ,forall_true_left,AllBound]

theorem countable_dense (hr : 0 ≤ r) (hw : Regular w) (T m s : ℝ) (B : Box) :
    supremum T r m s B w =
      sSup (costs (times r (s+T*r)) T r m s B w) := by
  obtain ⟨h₀,h⟩ := (costs_le (A := times r (s+T*r)) (T := T) (m := m) (s := s)
    (B := B) (w := w) hr).mp le_rfl
  obtain ⟨h₀',h'⟩ := (supremum_le (T := T) (m := m) (s := s) (B := B) (w := w) hr).mp le_rfl
  refine le_antisymm ((supremum_le hr).mpr ⟨h₀,?_⟩)
    ((costs_le hr).mpr ⟨h₀',fun a _ b _ => h' a b⟩)
  intro a b x y hp
  rcases hp.2.2.2.1.eq_or_lt with rfl|hab
  · exact (Z_le w le_rfl x y).trans (by simpa using h₀)
  obtain ⟨δ,hδ,hd⟩ := right_gap hw b (band y 1)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨c,hc,d,hd',hp',hac,hcb,hbd,hc',hd''⟩ :=
    pair_approx hp hab (lt_min hδ (div_pos hε speed_pos))
  have he := hd _ hbd (hd''.trans_le (add_le_add le_rfl (min_le_left _ _)))
  have hcε := (lt_div_iff₀' speed_pos).mp
    (show c-a < ε/speed by linarith only [hc',min_le_right δ (ε/speed)])
  exact (trim hw hac hcb hbd he).trans (add_le_add (h _ hc _ hd' _ _ hp') hcε.le)

@[fun_prop] theorem measurable_cost (a b : ℝ) (x y : ℤ) :
    Measurable (fun ξ => BoxBounds.Z (clocksAt ξ) a b x y) := by
  apply (RealTime.measurable_clipped (b-a).toNNReal {x} {y}).comp
    (f := fun ξ => BoxBounds.timeline (clocksAt ξ) a)
  exact Measurable.of_eval fun _ => read_measurable _ _

theorem measurable_sup (hr : 0 ≤ r) (hA : A.Countable) (T m s : ℝ) (B : Box) :
    Measurable (fun ξ => sSup (costs A T r m s B (clocksAt ξ))) := by
  apply measurable_of_Iic
  intro L
  simp only [preimage,mem_Iic,costs_le hr,ofPred_and,ofPred_forall]
  apply (MeasurableSet.const _).inter
  refine MeasurableSet.biInter hA fun a _ => MeasurableSet.biInter hA fun b _ =>
    MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => ?_
  exact MeasurableSet.iInter fun _ => measurableSet_le (measurable_cost a b x y) measurable_const

theorem aemeasurable_supremum (hr : 0 ≤ r) (T m s : ℝ) (B : Box) :
    AEMeasurable (fun ξ => supremum T r m s B (clocksAt ξ)) process :=
  ⟨_,measurable_sup hr (times_countable r (s+T*r)) T m s B,
    regular_history.mono fun _ hw => countable_dense hr hw T m s B⟩

theorem supremum_exponential (T D : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {t : ℝ≥0} {a s : ℝ}, Admissible t a → 0 ≤ s →
      ∀ B : Box, Short B (D*widthAt t a) →
      let X := fun ξ => supremum T t a s B (clocksAt ξ)
      AEMeasurable X process ∧ Integrable (fun ξ => exp (c/a*X ξ)) process ∧
      (∫ ξ, exp (c/a*X ξ) ∂process) ≤ C := by
  obtain ⟨c,C,hc,hC,h⟩ := exponential T D
  refine ⟨c,C,hc,hC,?_⟩
  intro t a s ha hs B hB
  obtain ⟨hi,hh⟩ := h ha hs B hB
  have hm := aemeasurable_supremum t.coe_nonneg T a s B
  have he : ∀ᵐ ξ ∂process, exp (c/a*supremum T t a s B (clocksAt ξ)) ≤
      exp (c/a*maximum T t a s B ξ) := by
    filter_upwards [maximal_cost T t a s B] with ξ hξ
    apply exp_monotone
    apply mul_le_mul_of_nonneg_left _ (div_pos hc ha.pos).le
    apply (supremum_le t.coe_nonneg).mpr
    obtain ⟨i,hj⟩ := tests_nonempty T t a B
    exact ⟨add_nonneg ((capped_nonneg _ _).trans (Finset.le_sup' (fun j => value s j ξ) hj))
      (mul_nonneg (by norm_num) speed_pos.le),hξ⟩
  have hf : Integrable (fun ξ => exp (c/a*supremum T t a s B (clocksAt ξ))) process := by
    apply hi.mono' (aemeasurable_const.mul hm).exp.aestronglyMeasurable
    filter_upwards [he] with ξ hξ
    rw [norm_of_nonneg (exp_pos _).le]
    exact hξ
  exact ⟨hm,hf,(integral_mono_ae hf hi he).trans hh⟩

end
end KPZ.EnvelopeBoxes
