module

public import KPZ.ExchangeLimit.Scale
public import KPZ.Exchange.Local

@[expose] public section

namespace KPZ.ExchangeLimit

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ ρ ν : LineLaw} {Q : FieldLaw} {τ : Time} {F : Passage} {f g : Line}
  {P : FieldLaw} {a b c d x y z v p q s t u ε δ C R : ℝ} {w : Pair} {n m : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Jump.Fixed Exchange
open Flat (Double)

theorem short_grid (hb : CurrentBound σ P) (p : ℝ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᵐ w ∂(σ.prod P : Measure Pair), ∀ᶠ n : ℕ in atTop, ∀ z, |z| ≤ exp n →
        |full (span n) p w z - (w.1 + linearDrift p) z| ≤ e n := by
  obtain ⟨C,q,hC,hq,h⟩ := hb ‖p‖₊ 1
  have hg := linearDrift_lipschitz (p := p) (A := ‖p‖₊) (by simp)
  refine ⟨_,small C q,?_⟩
  apply eventually_of_except (C := 4*C)
  intro n hn
  let d := canonicalWidth (span n)
  let M := exp n
  let u := 4*(n:ℝ)
  have hu : 1 ≤ u := by
    have hi : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold u;linarith
  have he := all_except (S := Finset.range (Jump.count M d))
    (P := fun (i : ℕ) (w : Pair) => ∀ z : ℝ, |z-(-M+i*d)| ≤ d →
      Bound canonicalHeight canonicalWidth C q (span n) u (addDrift (linearDrift p) w) z)
    (fun i _ => (h (span n) (span_le_one n) (-M+i*d) u hu).imp
      (fun _ hw => hw _ hg))
  rw [Finset.card_range] at he
  have hc := zero_lt_one.trans_le hC
  have hl : Jump.count M d*(C*exp (-u)) ≤ 4*C*exp (-(n:ℝ)) := by
    apply (mul_le_mul_of_nonneg_right (grids n) (show 0 ≤ C*exp (-u) by positivity)).trans_eq
    rw [mul_mul_mul_comm,← exp_add]
    congr 2
    unfold u
    ring
  apply (he.mono hl).imp
  intro w hw z hz
  obtain ⟨i,hi,h₁,h₂⟩ := Jump.grid_cover (canonicalWidth_pos (span n)) hz
  exact (hw i hi _ (abs_le.mpr (by
    unfold M d
    constructor <;> linarith only [h₁,h₂,canonicalWidth_pos (span n)]))).change

theorem caps (hb : CurrentBound σ P) (τ : Time) (p y : ℝ)
    {w : ℕ → Ω → Pair} (hw : ∀ n, MeasurePreserving (w n) μ (σ.prod P)) :
    ∀ᵐ v ∂μ, ∀ᶠ n : ℕ in atTop,
      Capped τ y (exp n) (addDrift (linearDrift p) (w n v)) := by
  let T : ℝ≥0 := ⟨τ.val,le_of_lt τ.property⟩
  obtain ⟨C,q,hC,hq,h⟩ := hb ‖p‖₊ T
  have hg := linearDrift_lipschitz (p := p) (A := ‖p‖₊) (by simp)
  have he : ∀ᵐ v ∂μ, ∀ᶠ n : ℕ in atTop, Bound canonicalHeight canonicalWidth C q τ n
      (addDrift (linearDrift p) (w n v)) y := by
    apply eventually_of_except (C := C)
    intro n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    apply ((h τ le_rfl y n hn').pull (hw n)).imp
    exact fun _ hu => hu _ hg y (by simpa using (canonicalWidth_pos τ).le)
  filter_upwards [he] with v hv
  filter_upwards [hv,room (C*canonicalWidth τ) q y] with n hn he'
  obtain ⟨hl,x,hx,hx'⟩ := captured hn (M := exp n)
    (by rw [mul_right_comm C];exact he')
  exact ⟨hl,x,abs_le.mpr hx,hx'⟩

theorem capped_diff (hf : Capped τ y R (f,F)) (hg : Capped τ y R (g,F))
    (he : ∀ z, |z| ≤ R → |f z-g z| ≤ ε) :
    |Profiles.evolve τ (f,F) y - Profiles.evolve τ (g,F) y| ≤ ε := by
  obtain ⟨x,hx,h₁⟩ := hf.optimum
  obtain ⟨u,hu,h₂⟩ := hg.optimum
  have hi := (hf.stable.maximizes y).2 (mem_range_self u)
  have hj := (hg.stable.maximizes y).2 (mem_range_self x)
  simp only [offer] at h₁ h₂ hi hj
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,hi,hj,(abs_le.mp (he x hx)).2,(abs_le.mp (he u hu)).1]

end
end KPZ.ExchangeLimit
