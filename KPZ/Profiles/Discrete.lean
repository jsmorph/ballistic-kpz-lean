module

public import KPZ.Profiles.Slab

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

open Interpolation Set
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
variable {α d h l r u₁ u₂ : ℝ} {i : ℤ} {p₀ : ℝ≥0∞} {κ : ℕ → ℕ} {ν : FieldLaw}

open scoped Intrinsic
variable {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time}

variable {p₁ : Pair} {F : Intrinsic.Passage} {f : Line}

open Comparison.Endpoint
variable {P : Sample} {w : Profile} {ω : Slice}

open Geodesics

def rewind (p₁ : Pair) : Pair := (p₁.1,Laws.reverseField p₁.2)

@[fun_prop]
theorem continuous_rewind : Continuous rewind :=
  continuous_fst.prodMk ((ContinuousMap.continuous_precomp (Z := ℝ) Laws.invert).comp continuous_snd)

theorem Converges.rewind_law (hl : Converges ρ κ A₀ W₀ σ ν) :
    MeasurePreserving rewind (σ.prod ν : Measure Pair) (σ.prod ν) :=
  (MeasurePreserving.id (σ : Measure Line)).prod hl.field.reversal

theorem kernel_line (hn : 0 < n) (hk : 0 < steps n τ) (P : Sample) (y : ℤ) (x : ℝ) :
    fieldAt (rewind (sample n P)).2 0 (stepTime n τ).val (stepTime n τ).property
      x ((y:ℝ)/spatialWidth n) =
    line (spatialWidth n*x) (fun i => (score0 y i (past (steps n τ) P)-speed*(steps n τ))/beta n) := by
  let k := steps n τ
  change rectangle (Interpolation.scale (spatialWidth n) n
    (y/spatialWidth n,-(stepTime n τ).val,x,-0)) (Intrinsic.value (beta n)) P.2 = _
  rw [rectangle_apply]
  have hw := spatialWidth_pos (Nat.cast_pos.mpr hn)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ht : (n:ℝ)*(-(stepTime n τ).val) = (Int.cast (-(k:ℤ)) : ℝ) := by
    rw [stepTime_val hn hk,mul_neg,mul_div_cancel₀ _ hn'.ne',Int.cast_neg,Int.cast_natCast]
  simp only [rectangle,Interpolation.scale,neg_zero,mul_zero,mul_div_cancel₀ _ hw.ne',
    ht,line_int,Free.line_zero]
  apply congrArg (line (spatialWidth n*x))
  funext i
  have hp : -(k:ℤ) < 0 := neg_neg_of_pos (Nat.cast_pos.mpr hk)
  have hd : duration (-(k:ℝ)) 0 = k := by simp [duration]
  simp only [Intrinsic.value,Pi.smul_apply,smul_eq_mul,Intrinsic.raw,ite_eq_left hp,
    Int.cast_zero,Int.cast_natCast,Int.cast_neg,hd,Q0,NNReal.coe_natCast,past,k]
  ring

def discreteOffer (n k : ℕ) (P : Sample) (y i : ℤ) : ℝ :=
  (value i P.1 + score0 y i (past k P) - speed*k)/beta n

theorem offer_line (hn : 0 < n) (hk : 0 < steps n τ) (P : Sample) (y : ℤ) (x : ℝ) :
    offer (stepTime n τ) (rewind (sample n P)) ((y:ℝ)/spatialWidth n) x =
      line (spatialWidth n*x) (discreteOffer n (steps n τ) P y) := by
  rw [offer,kernel_line hn hk]
  change line (spatialWidth n*x) (coord n) P.1 + _ = _
  simp only [line,coord,Pi.smul_apply,Pi.add_apply,smul_eq_mul,discreteOffer]
  ring

theorem restricted_output (hn : 0 < n) (hk : 0 < steps n τ) (y : ℤ)
    (hu : ∀ i : ℤ, |(i:ℝ)| ≤ 1+spatialWidth n*m →
      discreteOffer n (steps n τ) P y i ≤ output n (steps n τ) y P)
    (hl : ∃ i : ℤ, |(i:ℝ)| ≤ m*spatialWidth n ∧
      discreteOffer n (steps n τ) P y i = output n (steps n τ) y P) :
    restricted m (stepTime n τ) (rewind (sample n P)) ((y:ℝ)/spatialWidth n) =
      output n (steps n τ) y P := by
  have hw := spatialWidth_pos (Nat.cast_pos.mpr hn)
  apply le_antisymm
  · apply restricted_le
    intro x hx
    rw [offer_line hn hk]
    have h₁ := hu _ (Intrinsic.corner_size hw (.inl rfl) hx)
    have h₂ := hu _ (Intrinsic.corner_size hw (.inr rfl) hx)
    rw [line,smul_eq_mul,smul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁
      (sub_nonneg.mpr (Int.fract_lt_one _).le))
      (mul_le_mul_of_nonneg_left h₂ (Int.fract_nonneg _))).trans_eq (by ring)
  obtain ⟨i,hi,he⟩ := hl
  have hi' : |(i:ℝ)/spatialWidth n| ≤ m := by rw [abs_div,abs_of_pos hw,div_le_iff₀ hw];exact hi
  apply le_trans _ (le_restricted _ _ _ hi')
  rw [offer_line hn hk,mul_div_cancel₀ _ hw.ne',line_int,he]

theorem flat_restricted (hn : 0 < n) (hk : 0 < steps n τ) (m : ℕ) (P : Sample) :
    restricted m (stepTime n τ) (flatten (rewind (sample n P))) 0 =
      Free.window m (Intrinsic.field (steps n τ) (spatialWidth n) (beta n)
        (timeShift (-(steps n τ:ℝ)) P.2)) := by
  rw [restricted,Free.window]
  congr 2
  funext x
  change (0:ℝ) + fieldAt (rewind (sample n P)).2 _ _ _ _ (0:ℝ) = _
  have he := kernel_line hn hk P 0 x
  rw [Int.cast_zero,zero_div] at he
  rw [zero_add,he,Free.terminal_eq hk]
  simp [timeShift,past]

end
end KPZ.Profiles
