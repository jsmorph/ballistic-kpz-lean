module

public import KPZ.Delay.Endpoints
public import KPZ.Response.PriceChange

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response

variable {M : ℕ} {d : ℤ} {b : ℝ}

def wordMax (x y : ℤ) (b : ℝ) (r : History) : ℝ :=
  max (best r x : ℝ) (best r y + b)

def wordMean (B : Box) (t : ℝ≥0) (x y : ℤ) (b : ℝ) :=
  ∫ r, wordMax x y b r ∂historyLaw B t

def flatMax (x y : ℤ) (b : ℝ) (ω : Slice) :=
  max (flatLevel x ω) (flatLevel y ω + b)

def flatMean (t : ℝ≥0) (x y : ℤ) (b : ℝ) := ∫ ω, flatMax x y b ω ∂clocks t

theorem flatMax_integrable (t : ℝ≥0) (x y : ℤ) (b : ℝ) :
    Integrable (flatMax x y b) (clocks t) :=
  ((flatLevel_two t x).integrable (by norm_num)).sup
    (((flatLevel_two t y).integrable (by norm_num)).add (integrable_const _))

theorem wordMax_abs (B : Box) (t : ℝ≥0) (x y : ℤ) (b : ℝ) :
    ∀ᵐ ω ∂clocks t, ‖wordMax x y b (ω B)‖ ≤ flatMax x y b ω := by
  filter_upwards [finite_depth t] with ω hw
  rw [Real.norm_of_nonneg (by unfold wordMax; positivity)]
  exact max_le_max (Nat.cast_le.mpr ((hw x).le_seed _))
    (add_le_add_left (Nat.cast_le.mpr ((hw y).le_seed _)) _)

theorem wordMax_integrable (B : Box) (t : ℝ≥0) (x y : ℤ) (b : ℝ) :
    Integrable (wordMax x y b) (historyLaw B t) := by
  rw [← (clocks_in t B).integrable_comp (Measurable.of_discrete.aestronglyMeasurable)]
  exact (flatMax_integrable t x y b).mono'
    ((Measurable.of_discrete.comp (measurable_pi_apply B)).aestronglyMeasurable)
    (wordMax_abs B t x y b)

theorem mean_limit (B : ℕ → Box) (hB : ∀ m, window 0 m ⊆ B m)
    (t : ℝ≥0) (x y : ℤ) (b : ℝ) :
    Tendsto (fun m => wordMean (B m) t x y b) atTop (𝓝 (flatMean t x y b)) := by
  have he (m : ℕ) : wordMean (B m) t x y b = ∫ ω, wordMax x y b (ω (B m)) ∂clocks t :=
    (integral_preserving (clocks_in _ _) Measurable.of_discrete).symm
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (F := fun m ω => wordMax x y b (ω (B m)))
    (μ := clocks t) (f := flatMax x y b) (flatMax x y b)
    (fun m => ((Measurable.of_discrete (f := wordMax x y b)).comp (measurable_pi_apply (B m))).aestronglyMeasurable)
    (flatMax_integrable t x y b) (fun m => wordMax_abs (B m) t x y b) ?_
  filter_upwards [clocks_consistent t,finite_depth t] with ω hw hd
  obtain ⟨u,hu⟩ := (hd x).stabilizes hw
  obtain ⟨v,hv⟩ := (hd y).stabilizes hw
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (x.natAbs+u),eventually_ge_atTop (y.natAbs+v)] with m hm hn
  have h₁ := hu (B m) (fun i hi => hB m (mem_window.mpr (by rw [mem_window] at hi; omega)))
  have h₂ := hv (B m) (fun i hi => hB m (mem_window.mpr (by rw [mem_window] at hi; omega)))
  simp only [wordMax,flatMax,flatLevel,h₁,h₂]

def increment (M : ℕ) (t : ℝ≥0) (d : ℤ) (b : ℝ) :=
  wordMean (extended M) t (-1) d b - wordMean (window 0 M) t 0 d b

theorem pay_upper (hd : 0 < d) (hb : ordinary b) (t : ℝ≥0) (M : ℕ) :
    (historyLaw (extended M) t).real {r | Pay M d b r} ≤ 2 * increment M t d b := by
  let f := wordMax (-1) d b
  let g := wordMax 0 d b
  have hi := (relabel_law M d b t).integrable_comp_of_integrable
    (wordMax_integrable (extended M) t (-1) d b)
  have hj := (old_law M t).integrable_comp_of_integrable
    (wordMax_integrable (window 0 M) t 0 d b)
  change Integrable (fun r => f (relabel M d b [] r)) _ at hi
  change Integrable (fun r => g (old M r)) _ at hj
  rw [← bit_integral,increment,wordMean,wordMean,
    ← integral_preserving (relabel_law M d b t) (f := f) Measurable.of_discrete,
    ← integral_preserving (old_law M t) (f := g) Measurable.of_discrete,
    ← integral_sub hi hj,← integral_const_mul]
  apply integral_mono (bit_integrable _) ((hi.sub hj).const_mul _)
  intro r
  change bit (Pay M d b r) ≤ 2*(lagged d b (relabel M d b [] r) - maximum d b (old M r))
  have h : maximum d b (old M r) ≤ lagged d b (relabel M d b [] r) := dominant hd hb M r
  unfold bit Pay
  split <;> linarith

end
end KPZ.Delay
