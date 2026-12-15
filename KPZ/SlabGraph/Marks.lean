module

public import KPZ.SlabGraph.Deviation

@[expose] public section

namespace KPZ.SlabGraph

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields BoxBounds Comparison.Endpoint
noncomputable section

variable {n s : ℕ} {a b A u v C D K q δ ε : ℝ} {x y : ℤ}

open Barrier
variable {m : ℕ} {ω : Slice}

open MarkedRows
variable {h z : ℤ}

def pairMark (s m : ℕ) (a q ε C : ℝ) (x y : ℤ) (ω : Slice) : ℝ :=
  max (-edge s m a x y ω / C)
    (max (if |(y:ℝ)-x| ≤ widthAt s a / 8 then edge s m a x y ω / C else 0)
      ((|edge s m a x y ω-reference s a x y| /
        (ε*(1+reference s a x y)^(1/4:ℝ)))^(q+1/4)⁻¹))

def blockMark (s m : ℕ) (a b q ε C : ℝ) (h z : ℤ) (ω : Slice) :=
  (band ((h:ℝ)+z*s) s).fold max 1 fun x : ℤ =>
    (band x (b*s)).fold max 1 fun y => pairMark s m a q ε C x y ω

@[fun_prop] theorem measurable_pairMark (s m : ℕ) (a q ε C : ℝ) (x y : ℤ) :
    Measurable (pairMark s m a q ε C x y) := by
  unfold pairMark
  split <;> fun_prop

private theorem measurable_fold {f : ℤ → Slice → ℝ} (hm : ∀ i, Measurable (f i)) (D : Box) :
    Measurable (fun ω => D.fold max 1 fun x => f x ω) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.fold_insert hi]
    exact (hm i).max ih

@[fun_prop] theorem measurable_blockMark (s m : ℕ) (a b q ε C : ℝ) (h z : ℤ) :
    Measurable (blockMark s m a b q ε C h z) :=
  measurable_fold (fun x => measurable_fold (fun y => measurable_pairMark s m a q ε C x y) _) _

theorem pairMark_le (hC : 1 ≤ C) (hq : 8 ≤ q) (ha : 0 < a) (he : 0 < ε) (hu : 1 ≤ u) :
    pairMark s m a q ε C x y ω ≤ u ↔
      (-(C*u) ≤ edge s m a x y ω ∧
        (|(y:ℝ)-x| ≤ widthAt s a / 8 → edge s m a x y ω ≤ C*u)) ∧
      |edge s m a x y ω - reference s a x y| ≤ ε*allowance q (1+reference s a x y) u := by
  have hd := reference_nonneg ha s x y
  have hp : 0 < ε * (1+reference s a x y)^(1/4:ℝ) := by positivity
  have hr : 0 < q+1/4 := by linarith
  have hC' := zero_lt_one.trans_le hC
  rw [pairMark,max_le_iff,max_le_iff,
    rpow_inv_le_iff_of_pos (div_nonneg (abs_nonneg _) hp.le) (zero_le_one.trans hu) hr,
    div_le_iff₀' hp,mul_assoc ε,div_le_iff₀' hC',neg_le]
  unfold allowance
  rw [← and_assoc]
  split
  next h => simp [h,div_le_iff₀' hC']
  next h => simp [h,zero_le_one.trans hu]

theorem mark_one (s m : ℕ) (a b q ε C : ℝ) (h z : ℤ) (ω : Slice) :
    1 ≤ blockMark s m a b q ε C h z ω := (Finset.le_fold_max _).mpr (Or.inl le_rfl)

theorem mark_controls (hC : 1 ≤ C) (hq : 8 ≤ q) (ha : 0 < a) (he : 0 < ε)
    (hx : x ∈ band ((h:ℝ)+z*s) s) (hy : |(y:ℝ)-x| ≤ b*s) (m : ℕ) (ω : Slice) :
    let U := blockMark s m a b q ε C h z ω
    (-(C*U) ≤ edge s m a x y ω ∧
      (|(y:ℝ)-x| ≤ widthAt s a / 8 → edge s m a x y ω ≤ C*U)) ∧
    |edge s m a x y ω - reference s a x y| ≤ ε*allowance q (1+reference s a x y) U := by
  apply (pairMark_le hC hq ha he (mark_one _ _ _ _ _ _ _ _ _ _)).mp
  unfold blockMark
  exact (Finset.le_fold_max _).mpr (Or.inr
    ⟨x,hx,(Finset.le_fold_max _).mpr (Or.inr ⟨y,mem_band.mpr hy,le_rfl⟩)⟩)

theorem block_tail {L : ℝ} (hA : 1 ≤ A) (hb : 0 < b) (hb' : b < 1)
    (hq : 8 ≤ q) (hL : 1 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε, 0 < ε → ∀ᶠ s : ℕ in atTop, ∀ m, 20*s ≤ m →
      ∀ a, Scale A s a → CenteredEstimate s a b q L → ∀ h z : ℤ, ∀ u : ℝ, 1 ≤ u →
        (clocks s).real {ω | u < blockMark s m a b q ε C h z ω} ≤ 9*(C+11)*exp (-u) := by
  obtain ⟨C,hC,he⟩ := edge_extreme hA
  refine ⟨C,hC,fun ε hε => ?_⟩
  filter_upwards [he,edge_deviation hb' hq hL hε A] with s he hd m hm a ha hc h z u hu
  have hs := zero_lt_one.trans_le ha.base
  let P := (C+11)*exp (-u)/(s:ℝ)^2
  have hp : 0 < P := by unfold P; positivity
  have h₁ (x y : ℤ) (hy : y ∈ band x (b*s)) :
      Except (clocks s) P fun ω => pairMark s m a q ε C x y ω ≤ u := by
    have hh := (he m hm a ha x y u hu).and
      (hd m hm a ha hc x y (mem_band.mp hy) u hu)
    exact (hh.mono (d := P) (by unfold P; rw [← add_div,add_mul])).imp
      fun _ hω => (pairMark_le hC hq ha.pos hε hu).mpr hω
  have h₂ (x : ℤ) (_ : x ∈ band ((h:ℝ)+z*s) s) :
      Except (clocks s) (3*s*P) fun ω =>
        (band x (b*s)).fold max 1 (fun y => pairMark s m a q ε C x y ω) ≤ u := by
    apply ((Drift.all_except (h₁ x)).mono (d := 3*s*P) ?_).imp
    · exact fun _ hω => (Finset.fold_max_le _).mpr ⟨hu,hω⟩
    have hl : ((band x (b*s)).card:ℝ) ≤ 3*s :=
      (card_band _ (by positivity)).trans (by
        linarith [ha.base,mul_le_of_le_one_left hs.le hb'.le])
    exact mul_le_mul_of_nonneg_right hl hp.le
  apply le_trans _ ((Drift.all_except h₂).mono (d := 9*(C+11)*exp (-u)) ?_)
  · apply measureReal_mono _ (measure_ne_top _ _)
    exact fun ω hω hh => not_lt_of_ge ((Finset.fold_max_le _).mpr ⟨hu,hh⟩) hω
  have hl : ((band ((h:ℝ)+z*s) s).card:ℝ) ≤ 3*s :=
    (card_band _ hs.le).trans (by linarith [ha.base])
  apply (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 3*s*P)).trans_eq
  unfold P
  field_simp
  ring

def marks (s m : ℕ) (a b q ε C : ℝ) (h : ℤ) (ω : Sample n) : Table n :=
  fun i z => blockMark s m a b q ε C h z (ω i)

theorem marks_spec (h : ℤ)
    (ht : ∀ z : ℤ, ∀ u : ℝ, 1 ≤ u →
      (clocks s).real {ω | u < blockMark s m a b q ε C h z ω} ≤ 9*(C+11)*exp (-u)) (n : ℕ) :
    Marks (grid s n) (marks s m a b q ε C h) (9*(C+11)) := by
  refine ⟨measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun z =>
    (measurable_blockMark s m a b q ε C h _).comp (measurable_pi_apply i),
    fun ω i z => zero_le_one.trans (mark_one _ _ _ _ _ _ _ _ _ _),?_,?_⟩
  · intro i z u hu
    exact (ENNReal.toReal_mono (measure_ne_top _ _)
      ((measurePreserving_eval (fun _ : Fin n => clocks s) i).measure_preimage_le
        {ω | u < blockMark s m a b q ε C h z ω})).trans (ht z u hu)
  exact iIndepFun_pi (X := fun _ : Fin n => fun ω z => blockMark s m a b q ε C h z ω)
    (fun i => (measurable_pi_iff.mpr fun _ =>
      measurable_blockMark s m a b q ε C h _).aemeasurable)

end

end KPZ.SlabGraph
