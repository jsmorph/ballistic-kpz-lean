module

public import KPZ.FlatProfile.Basic
public import KPZ.FlatProfile.Grid

@[expose] public section

namespace KPZ.FlatProfile

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open Profiles Calibration Fields Interpolation Intrinsic Intervals Geodesics KPZDirectedLandscape
noncomputable section

variable {n m : ℕ} {w α R δ : ℝ} {η : Timeline} {P : FieldLaw}
  {W A : ℕ → ℝ} {k : ℕ → ℕ}

open Comparison.Endpoint Comparison.Motion
variable {D : ℝ}

def trim (m : ℕ) (F : Passage) : Line :=
  ⟨restricted m unitTime (0,F),
    continuous_restricted _ continuous_const continuous_const continuous_id⟩

@[fun_prop] theorem continuous_trim (m : ℕ) : Continuous (trim m) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_restricted _ continuous_const (continuous_const.prodMk continuous_fst)
    continuous_snd

def truncated (m : ℕ) (w : ℝ) (F : Passage) : Passage × Line :=
  (F,grid w⁻¹ (trim m F))

@[fun_prop] theorem continuous_truncated (m : ℕ) (w : ℝ) : Continuous (truncated m w) :=
  continuous_id.prodMk (continuous_grid.comp (continuous_const.prodMk (continuous_trim m)))

theorem layer_value (hn : 0 < n) (hw : 0 < w) (α : ℝ) (η : Timeline) (i : ℤ) (x : ℝ) :
    offer unitTime (0,Spatial.layer n w α η) (i/w) x =
      line (w*x) (fun j => (score0 i j (Spatial.history n η) - speed*n)/α) := by
  have hk : 0 < steps n unitTime := by rwa [PointSource.steps_unit]
  have he := Spatial.layer_eval hn hk w α x (i/w) η
  rw [PointSource.step_unit hn,PointSource.steps_unit] at he
  simp only [offer,ContinuousMap.zero_apply,zero_add,he,mul_div_cancel₀ _ hw.ne',line_int]
  apply congrArg (line (w*x))
  funext j
  simp only [Q0,NNReal.coe_natCast]
  ring

private theorem locate {i o : ℤ} (hn : 0 < n) (hD : 1 ≤ D)
    (hd : FiniteDepth (Spatial.history n η) i) (hl : Localized gridTimes n D R η)
    (hi : Near n D i) (ho : passageScore i o (Spatial.history n η) = ↑(seed i (Spatial.history n η))) :
    Near n R o := by
  have ht : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hv : Slab gridTimes n (-(n:ℝ)) 0 :=
    ⟨by simpa using mem_grid (-(n:ℤ)),by simpa using mem_grid 0,by simp,
      neg_neg_of_pos ht,by simp⟩
  have hh : (n:ℝ≥0) ≤ D*(0- -(n:ℝ)) := by
    simp only [NNReal.coe_natCast,zero_sub,neg_neg]
    exact le_mul_of_one_le_left ht.le hD
  have hp : reaches false (η (-(n:ℝ),0)) i o := by
    change passageScore i o (Spatial.history n η) ≠ ⊥
    rw [ho]
    exact WithBot.coe_ne_bot
  have hc : passage (-(n:ℝ)) 0 i o η ≤ passage (-(n:ℝ)) 0 i i η + 2*beta n := by
    change Q0 _ i o (Spatial.history n η) ≤ Q0 _ i i (Spatial.history n η) + _
    rw [Q0,Q0,score0_eq ho]
    linarith only [score0_le_seed hd i,beta_pos n]
  exact (hl (Problem.free hv hh hi hp hc)).2.1

theorem trim_grid {i : ℤ} (hn : 0 < n) (hw : 0 < w) (ha : 0 < α) (hD : 1 ≤ D)
    (hd : FiniteDepth (Spatial.history n η) i) (hl : Localized gridTimes n D R η)
    (hi : Near n D i) (hm : R*spatialWidth n ≤ m*w) :
    trim m (Spatial.layer n w α η) (i/w) = ((height i (clocksAt n η):ℝ)-speed*n)/α := by
  rw [height_reversal, Function.comp_apply, reversed]
  apply le_antisymm
  · apply restricted_le
    intro x _
    rw [layer_value hn hw, line, smul_eq_mul, smul_eq_mul]
    have hu (j : ℤ) := div_le_div_of_nonneg_right
      (sub_le_sub (score0_le_seed hd j) (le_refl (speed*n))) ha.le
    exact blend _ _ _ _ (Int.fract_nonneg _) (Int.fract_lt_one _).le (hu _) (hu _)
  obtain ⟨o,ho⟩ := Free.seed_attained hd
  have hv : |(o:ℝ)/w| ≤ m := by
    rw [abs_div,abs_of_pos hw,div_le_iff₀ hw]
    exact le_trans (locate hn hD hd hl hi ho) hm
  refine le_trans ?_ (le_restricted _ _ _ hv)
  rw [layer_value hn hw,mul_div_cancel₀ _ hw.ne',line_int,score0_eq ho]

variable {B : ℝ}

theorem width_large (hs : Scales W A B) : Tendsto W atTop atTop := by
  have ht := (spatialWidth_tendsto beta_growth).comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  have hb := zero_lt_one.trans_le hs.factor
  refine tendsto_atTop_mono' _ ?_ (ht.atTop_div_const hb)
  filter_upwards [hs.eventually] with n hn
  exact (div_le_iff₀ hb).mpr (hn.2.trans_eq (mul_comm _ _))

theorem capture (hs : Scales W A B) (L : ℕ) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Except process δ fun η =>
      ∀ y : ℝ, |y| ≤ L → profile n (W n) (A n) (clocksAt n η) y =
        grid (W n)⁻¹ (trim m (Spatial.layer n (W n) (A n) η)) y := by
  let D := 1 + B*L
  have hb := zero_lt_one.trans_le hs.factor
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  obtain ⟨C,p,hC,_,h⟩ := localization Range.estimates hD
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at ht
  obtain ⟨r,hr,hr'⟩ := ((eventually_ge_atTop 1).and (ht.eventually_lt_const hδ)).exists
  have hc := zero_lt_one.trans_le hC
  have hr₀ := zero_lt_one.trans_le hr
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (C*r^p*B)] with m hm
  filter_upwards [hs.eventually,((spatialWidth_tendsto beta_growth).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n hn hw
  change 1 ≤ spatialWidth n at hw
  have h₀ := hn.1
  have h₁ : C*r^p*spatialWidth n ≤ m*W n :=
    (mul_le_mul_of_nonneg_left hn.2 (by positivity : 0 ≤ C*r^p)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hm h₀.width.le)
  apply ((h gridTimes countable_grid n (by exact_mod_cast h₀.time) r hr).mono hr'.le).eventually
  filter_upwards [(past_clock n).quasiMeasurePreserving.ae (finite_depth _)] with η hd hl y hy
  have he (i : ℤ) (hi : Corner (W n*y) i) : trim m (Spatial.layer n (W n) (A n) η) (i/W n) =
      ((height i (clocksAt n η):ℝ)-speed*n)/A n := by
    refine trim_grid h₀.time h₀.width h₀.amplitude hD (hd i) hl ?_ h₁
    apply le_trans (Intrinsic.corner_size h₀.width hi hy)
    unfold D
    linarith only [hw,mul_le_mul_of_nonneg_right h₀.upper (Nat.cast_nonneg (α := ℝ) L)]
  rw [grid_inv h₀.width]
  simp only [profile,PointSource.gridLine,ContinuousMap.coe_mk,line,he _ (.inl rfl),he _ (.inr rfl)]

end

end KPZ.FlatProfile
