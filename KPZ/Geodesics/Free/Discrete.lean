module

public import KPZ.Geodesics.Free.Maximum

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

namespace Free

open Real Intrinsic Intervals Calibration Fields
open Comparison Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {W A : ℕ → ℝ} {k l : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T J : ℝ≥0}
  {i j m o : ℤ} {n : ℕ} {ρ : Timeline}
  {K : ℕ} {w α : ℝ}
  {ι : Type*} {l₀ : Filter ι} {X : ι → Model K B R C p r L}
  {η E : ℝ}
  {ω : Slice}

open Interpolation

theorem seed_attained (hd : FiniteDepth ω i) :
    ∃ o : ℤ, passageScore i o ω = ↑(seed i ω) := by
  obtain ⟨B,v,hv,he⟩ := hd.attained
  refine ⟨endpoint i v,passageScore_eq.mpr ⟨⟨B,v,hv,?_,he.ge⟩,?_⟩⟩
  · rw [endpoint_disp,add_sub_cancel_left]
  rintro ⟨A,u,hu,_,hk⟩
  exact (Nat.not_succ_le_self _) (hk.trans (hu.le_best.trans (hd.le_seed A)))

theorem duration_eq (n : ℕ) : duration 0 n = n := by
  ext
  rw [Endpoint.span (Nat.cast_nonneg _),sub_zero,NNReal.coe_natCast]

theorem law_start (n : ℕ) :
    MeasurePreserving (fun ρ : Timeline => ρ (0,n)) process (clocks n) := by
  simpa only [duration_eq] using clock_law 0 n

def flat (n : ℕ) (α : ℝ) (ω : Slice) := ((height 0 ω:ℝ)-speed*n)/α
def best (n : ℕ) (α : ℝ) (ρ : Timeline) := ((seed 0 (ρ (0,n)):ℝ)-speed*n)/α

@[fun_prop] theorem measurable_flat (n : ℕ) (α : ℝ) : Measurable (flat n α) := by
  unfold flat
  fun_prop

@[fun_prop] theorem measurable_best (n : ℕ) (α : ℝ) : Measurable (best n α) := by
  unfold best
  fun_prop

theorem integral_best {f : ℝ → ℝ} (hf : Measurable f) (n : ℕ) (α : ℝ) :
    (∫ ω, f (flat n α ω) ∂clocks n) = ∫ ρ, f (best n α ρ) ∂process := by
  let g (ω : Slice) := f (((seed 0 ω:ℝ)-speed*n)/α)
  have hg : Measurable g := by unfold g; fun_prop
  simp only [flat,height_reversal,Function.comp_apply]
  exact (integral_preserving (reverse_clocks n) hg).trans (integral_preserving (law_start n) hg).symm

theorem line_zero (f : ℤ → ℝ) : line 0 f = f 0 := by simpa using line_int 0 f

theorem line_nat (f : ℤ → ℝ) (n : ℕ) : line n f = f n := by simpa using line_int (n:ℤ) f

theorem terminal_eq (hn : 0 < n) (w α y : ℝ) (ρ : Timeline) :
    terminal (Intrinsic.field n w α ρ) y =
      line (w*y) (fun i => (score0 0 i (ρ (0,n))-speed*n)/α) := by
  change rectangle (scale w n (0,0,y,1)) (value α) ρ = _
  rw [rectangle_apply]
  simp only [rectangle,scale,mul_zero,mul_one,line_zero,line_nat]
  apply congrArg (line (w*y))
  funext i
  have hp : (0:ℤ) < n := by exact_mod_cast hn
  simp only [value,Pi.smul_apply,smul_eq_mul,Intrinsic.raw,ite_eq_left hp,
    Int.cast_zero,Int.cast_natCast,duration_eq,Q0,NNReal.coe_natCast]
  ring

theorem terminal_le (hn : 0 < n) (ha : 0 < α) (hd : FiniteDepth (ρ (0,n)) 0) (w y : ℝ) :
    terminal (Intrinsic.field n w α ρ) y ≤ best n α ρ := by
  have hu (i : ℤ) : (score0 0 i (ρ (0,n))-speed*n)/α ≤ best n α ρ :=
    div_le_div_of_nonneg_right (sub_le_sub (score0_le_seed hd i) le_rfl) ha.le
  rw [terminal_eq hn,Interpolation.line,smul_eq_mul,smul_eq_mul]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hu _)
    (sub_nonneg.mpr (Int.fract_lt_one _).le)) (mul_le_mul_of_nonneg_left (hu _)
      (Int.fract_nonneg _)))
  exact le_of_eq (by ring)

theorem terminal_best (hn : 0 < n) (hw : 0 < w)
    (ho : passageScore 0 o (ρ (0,n)) = ↑(seed 0 (ρ (0,n)))) (α : ℝ) :
    terminal (Intrinsic.field n w α ρ) (o/w) = best n α ρ := by
  rw [terminal_eq hn,mul_div_cancel₀ _ hw.ne',line_int,score0_eq ho]
  rfl

theorem maximum_best (hn : 0 < n) (hw : 0 < w) (ha : 0 < α)
    (hd : FiniteDepth (ρ (0,n)) 0) :
    maximum (Intrinsic.field n w α ρ) = best n α ρ := by
  obtain ⟨o,ho⟩ := seed_attained hd
  exact maximum_eq (terminal_le hn ha hd _) (terminal_best hn hw ho _)


theorem window_best (hn : 0 < n) (hw : 0 < w) (ha : 0 < α)
    (hd : FiniteDepth (ρ (0,n)) 0) (hl : Localized gridTimes n 1 R ρ)
    {m : ℕ} (hm : R*spatialWidth n ≤ m*w) :
    window m (Intrinsic.field n w α ρ) = best n α ρ := by
  have hn' : (0:ℝ≥0) < n := by exact_mod_cast hn
  have ht : (0:ℝ) < n := by exact_mod_cast hn
  have hs : Motion.Slab gridTimes n 0 n := by
    refine ⟨by simpa using mem_grid 0,by simpa using mem_grid (n:ℤ),?_,ht,?_⟩ <;> simp
  obtain ⟨o,ho⟩ := seed_attained hd
  have hi : Near (n:ℝ≥0) 1 0 := by simpa [Motion.Near] using (spatialWidth_pos hn').le
  have hp : reaches false (ρ (0,n)) 0 o := by
    change passageScore 0 o (ρ (0,n)) ≠ ⊥
    rw [ho]
    exact WithBot.coe_ne_bot
  have hc : passage 0 n 0 o ρ ≤ passage 0 n 0 0 ρ + 2*beta n := by
    unfold passage Q0
    rw [score0_eq ho]
    linarith only [score0_le_seed hd 0,beta_pos n]
  have h := (hl (Problem.free hs (by simp) hi hp hc)).2.1
  refine window_eq (terminal_le hn ha hd _) (terminal_best hn hw ho _) ?_
  rw [abs_div,abs_of_pos hw,div_le_iff₀ hw]
  exact le_trans h hm

theorem agree (hh : Hypotheses) (hs : Scales W A B) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ r : ℝ, 1 ≤ r → ∀ m : ℕ, C*r^p*B ≤ m →
      ∀ᶠ n in atTop, Except process (C*exp (-r)) (fun ρ =>
        window m (Intrinsic.field n (W n) (A n) ρ) = best n (A n) ρ) := by
  obtain ⟨C,p,hC,hp,hl⟩ := localization hh (le_refl (1:ℝ))
  refine ⟨C,p,hC,hp,?_⟩
  intro r hr m hm
  filter_upwards [hs.eventually] with n hn
  have h₀ : (1:ℝ≥0) ≤ n := by exact_mod_cast hn.1.time
  apply (hl gridTimes countable_grid n h₀ r hr).eventually
  filter_upwards [(law_start n).quasiMeasurePreserving.ae (finite_depth n)] with ρ hd hu
  refine window_best hn.1.time hn.1.width hn.1.amplitude (hd 0) hu ?_
  have h₁ := zero_lt_one.trans_le hC
  have h₂ := zero_lt_one.trans_le hr
  exact (mul_le_mul_of_nonneg_left hn.2 (by positivity : 0 ≤ C*r^p)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hm hn.1.width.le)

end Free

end
end KPZ.Geodesics
