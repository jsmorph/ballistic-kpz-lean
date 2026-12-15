module

public import KPZ.Drift.Window

@[expose] public section

namespace KPZ.Drift

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T : ℝ≥0} {w : Pair}

open ProbabilityTheory
variable {V : ℝ≥0}
variable {j : ℝ → ℝ} {n m : ℕ}

namespace Parabola

def Stable (τ : Time) (w : Pair) : Prop :=
  ∀ g : Line, ∀ {A : ℝ≥0}, LipschitzWith A g → localized τ (addDrift g w)

theorem stable (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν) (τ : Time) :
    ∀ᵐ w ∂(σ.prod ν : Measure Pair), Stable τ w :=
  (optimized hρ hl).mono fun _ h => h τ

theorem Stable.linear (h : Stable τ w) (p : ℝ) :
    localized τ (addDrift (linearDrift p) w) :=
  h _ (linearDrift_lipschitz (A := ‖p‖₊) (by simp))

def clip (b p : ℝ) : Line := segment (-b) b p

@[simp] theorem clip_zero (b : ℝ) : clip b 0 = 0 := by
  ext
  simp [clip,segment_apply]

@[simp] theorem clip_at_zero (b p : ℝ) : clip b p 0 = 0 := segment_zero _ _ _

theorem clip_inside (hx : |x| ≤ b) (p : ℝ) : clip b p x = p*x :=
  segment_inside (neg_nonpos.mpr ((abs_nonneg _).trans hx)) ((abs_nonneg _).trans hx)
    (abs_le.mp hx).1 (abs_le.mp hx).2 p

theorem clip_linear (b p x : ℝ) : clip b p x = p*clip b 1 x := by
  rw [clip,clip,segment_apply,segment_apply,one_mul]

theorem clip_lipschitz (b : ℝ) (hp : |p| ≤ A) : LipschitzWith A (clip b p) :=
  segment_lipschitz _ _ hp

theorem Stable.clipped (h : Stable τ w) (b p : ℝ) :
    localized τ (addDrift (clip b p) w) :=
  h _ (clip_lipschitz _ (A := ‖p‖₊) (by simp))

def payoff (τ : Time) (w : Pair) (x : ℝ) := offer τ w 0 x - w.1 0

theorem formula (h : localized τ (addDrift g w)) (hg : g 0 = 0) :
    IsGreatest (range (fun x => payoff τ w x + g x)) (gain τ g 0 w) := by
  have he (x : ℝ) : payoff τ w x + g x =
      offer τ (addDrift g w) 0 x - w.1 0 := by
    simp only [payoff,offer,addDrift,ContinuousMap.add_apply]
    ring
  obtain ⟨⟨x,hx⟩,hh⟩ := h.maximizes 0
  rw [gain,hg,add_zero]
  refine ⟨⟨x,(he x).trans (by rw [hx])⟩,?_⟩
  rintro _ ⟨y,rfl⟩
  dsimp only
  rw [he]
  exact sub_le_sub_right (hh (mem_range_self y)) _

theorem Stable.linear_max (h : Stable τ w) (p : ℝ) :
    IsGreatest (range (fun x => payoff τ w x + p*x)) (gain τ (linearDrift p) 0 w) :=
  formula (h.linear p) (by simp)

theorem Stable.clip_max (h : Stable τ w) (b p : ℝ) :
    IsGreatest (range (fun x => payoff τ w x + clip b p x)) (gain τ (clip b p) 0 w) :=
  formula (h.clipped b p) (by simp)

theorem gain_add (τ : Time) (f g : Line) (w : Pair) (y : ℝ) :
    gain τ g y (addDrift f w) = gain τ (f+g) y w := by
  simp only [gain,addDrift,ContinuousMap.add_apply,add_assoc]

def response (τ : Time) (w : Pair) :=
  gain τ (linearDrift 1) 0 w + gain τ (linearDrift (-1)) 0 w - 2*gain τ 0 0 w

def delta (τ : Time) (b p : ℝ) (w : Pair) :=
  gain τ (clip b (p+1)) 0 w + gain τ (clip b (p-1)) 0 w - 2*gain τ (clip b p) 0 w

theorem delta_shift (τ : Time) (b p : ℝ) (w : Pair) :
    delta τ b 0 (addDrift (clip b p) w) = delta τ b p w := by
  simp only [delta,gain_add,clip,← segment_add,zero_add,sub_eq_add_neg,add_zero]

theorem Stable.delta_nonneg (h : Stable τ w) (b p : ℝ) : 0 ≤ delta τ b p w := by
  obtain ⟨x,hx⟩ := (h.clip_max b p).1
  have hh (q : ℝ) := (h.clip_max b q).2 (mem_range_self x)
  dsimp only at hx
  rw [delta,← hx,clip_linear b p x]
  have h₁ := hh (p+1)
  have h₂ := hh (p-1)
  rw [clip_linear] at h₁ h₂
  linarith only [h₁,h₂]

theorem Stable.delta_le (h : Stable τ w) (b : ℝ) :
    delta τ b 0 w ≤ response τ w := by
  obtain ⟨x,hx⟩ := (h.clip_max b 1).1
  obtain ⟨y,hy⟩ := (h.clip_max b (-1)).1
  have ht := (clip_lipschitz b (A := 1) (p := 1) (by norm_num)).dist_le_mul x y
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul] at ht
  have hv := (le_abs_self _).trans ht
  have hp (z : ℝ) := (h.linear_max 1).2 (mem_range_self z)
  have hn (z : ℝ) := (h.linear_max (-1)).2 (mem_range_self z)
  dsimp only at hx hy
  rw [delta,response,zero_add,zero_sub,clip_zero,← hx,← hy,clip_linear b (-1)]
  rcases le_total y x with hl|hl
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hv
    linarith only [hv,hp x,hn y]
  rw [abs_of_nonpos (sub_nonpos.mpr hl)] at hv
  linarith only [hv,hp y,hn x]

theorem Stable.response_nonneg (h : Stable τ w) : 0 ≤ response τ w :=
  (h.delta_nonneg 1 0).trans (h.delta_le 1)

end Parabola

end
end KPZ.Drift
