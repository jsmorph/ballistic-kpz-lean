module

public import KPZ.Horizon.Chain
public import KPZ.Horizon.Pair
public import KPZ.Reference.Convergence

@[expose] public section

namespace KPZ.Horizon

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference
open Profiles hiding position
open KPZDirectedLandscape Intrinsic Drift Set

abbrev Seed := Row × Line
abbrev Seeds := Seed × Seed

structure Good (v : Seed) : Prop where
  clock : Reference.Regular v.1
  pinned : v.2 0 = 0
  small : Sublinear v.2

def sampleRows (a b : ℝ) (n : ℕ) (w : Seeds) :=
  (input a n w.1,input b n w.2)

def lines (w : Seeds) : Line × Line := (w.1.2,w.2.2)

def advantage (a b : ℝ) (w : Seeds) (n : ℕ) : Row := fun i =>
  scaledInput b n w.2 i - min (scaledInput a n w.1 (i-1)) (scaledInput a n w.1 i)

def level (a b : ℝ) (w : Seeds) (n : ℕ) : Row :=
  fun i => higher (sampleRows a b n w) i / (2*n)

def bonus (a b : ℝ) (w : Seeds) (n : ℕ) : Row :=
  fun i => level a b w n i - scaledInput a n w.1 i

variable {w : Seeds} {v : Seed} {n : ℕ} {i j : ℤ} {a b r ε : ℝ}

theorem Good.input_limit (h : Good v) (p : ℝ) {N : ℕ → ℕ} {i : ℕ → ℤ}
    (hN : Tendsto N atTop atTop) (hi : Tendsto (fun k => position (N k) (i k)) atTop (𝓝 r)) :
    Tendsto (fun k => scaledInput p (N k) v (i k)) atTop (𝓝 (v.2 r+p*r)) := by
  simpa only [h.pinned,sub_zero] using h.clock.input_limit p v.2 (j := i) hN hi

theorem score_scaled (a b : ℝ) (w : Seeds) (n : ℕ) (i : ℤ) :
    let u := sampleRows a b n w
    score (lower u) (Reference.profile u.2 0) i / (2*n) = advantage a b w n i := by
  simp only [score,lower,Reference.profile,add_zero,sampleRows,advantage,scaledInput,sub_div,
    min_div_div_right (by positivity : 0 ≤ 2*(n:ℝ))]

theorem bonus_le_iff (hn : 0 < n)
    (h : bounded (advantage a b w n) i) :
    bonus a b w n i ≤ r ↔ ∀ j ≤ i, advantage a b w n j ≤ r := by
  let u := sampleRows a b n w
  have hp : 0 < 2*(n:ℝ) := by positivity
  have he : ∀ j, score (lower u) (Reference.profile u.2 0) j / (2*n) = advantage a b w n j :=
    score_scaled a b w n
  obtain ⟨C,hc⟩ := h
  have hb : bounded (score (lower u) (Reference.profile u.2 0)) i :=
    ⟨C*(2*n),fun j hj => (div_le_iff₀ hp).mp ((he j).trans_le (hc j hj))⟩
  change (lower u i + peak (score (lower u) (Reference.profile u.2 0)) i) / (2*n) -
    scaledInput a n w.1 i ≤ r ↔ _
  have hl : lower u i / (2*n) = scaledInput a n w.1 i := by simp [u,lower,sampleRows,Reference.profile,scaledInput]
  rw [add_div,hl,add_sub_cancel_left,div_le_iff₀ hp,peak_le_iff hb]
  simp only [← he,div_le_iff₀ hp]

theorem position_mono (n : ℕ) : Monotone (position n) := by
  intro i j h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem position_prev (n : ℕ) (i : ℤ) :
    position n (i-1) = position n i - 1/(n:ℝ)^2 := by
  simp [position,sub_div]

theorem advantage_limit (h₁ : Good w.1) (h₂ : Good w.2) (a b : ℝ)
    {N : ℕ → ℕ} {i : ℕ → ℤ} (hN : Tendsto N atTop atTop)
    (hi : Tendsto (fun k => position (N k) (i k)) atTop (𝓝 r)) :
    Tendsto (fun k => advantage a b w (N k) (i k)) atTop (𝓝 (gap a b w.1.2 w.2.2 r)) := by
  have hδ : Tendsto (fun k => 1/(N k:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp hN))
  have hj : Tendsto (fun k => position (N k) (i k-1)) atTop (𝓝 r) := by
    simp only [position_prev]
    simpa only [sub_zero] using hi.sub hδ
  have ht := (h₂.input_limit b hN hi).sub ((h₁.input_limit a hN (i := fun k => i k-1) hj).min
    (h₁.input_limit a hN hi))
  rw [min_self] at ht
  exact ht

end
end KPZ.Horizon
