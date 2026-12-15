module

public import KPZ.TiltLaw.Continue

@[expose] public section

namespace KPZ.TiltLaw

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open Drift Equilibrium KPZDirectedLandscape
open scoped Intrinsic
variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T V : ℝ≥0} {w : Pair}
  {n m j : ℕ}

open Intrinsic
variable {s t : ℝ} {α β : Time} {F : Passage}

def mean (σ : LineLaw) (ν : FieldLaw) (p : ℝ) (τ : Time) :=
  ∫ w, gain τ (linearDrift p) 0 w ∂(σ.prod ν : Measure Pair)

theorem integrable_gain (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (p : ℝ) (τ : Time) :
    Integrable (gain τ (linearDrift p) 0) (σ.prod ν : Measure Pair) := by
  obtain ⟨_,_,h⟩ := moments hρ hl |p|.toNNReal τ.val.toNNReal
  exact ((h τ (Real.le_coe_toNNReal _) 0).1 _
    (linearDrift_lipschitz (Real.le_coe_toNNReal _))).1.integrable (by norm_num)

theorem mean_bounded (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν) (p : ℝ) :
    ∃ C, ∀ τ : Time, τ.val ≤ 1 → |mean σ ν p τ| ≤ C := by
  obtain ⟨C,hC,h⟩ := norms hρ hl |p|.toNNReal 1 (q := 1) le_rfl (by simp)
  refine ⟨C*A₀ unitTime,fun τ hτ => ?_⟩
  obtain ⟨_,_,_,_,_,hg⟩ := h τ (by simpa using hτ) 0
  exact ((hg _ (linearDrift_lipschitz (Real.le_coe_toNNReal _))).mean le_rfl).trans
    (mul_le_mul_of_nonneg_left (hl.height_mono (show τ ≤ unitTime from hτ)) (zero_le_one.trans hC))

theorem mean_add_of (hl : Geodesics.Laws.Limit ν)
    (hi : MeasurePreserving (advance α p) (σ.prod ν : Measure Pair) σ)
    (ho : ∀ τ, ∀ᵐ w ∂(σ.prod ν : Measure Pair), localized τ (addDrift (linearDrift p) w))
    (hint : ∀ τ, Integrable (gain τ (linearDrift p) 0) (σ.prod ν : Measure Pair)) (β : Time) :
    mean σ ν p (more α β) = mean σ ν p α + mean σ ν p β := by
  have hd := (restart_law hl hi β).comp (measurable_gain β (linearDrift p) 0)
  have hi₂ := hd.integrable_iff.mp (hint β)
  have hh : ∀ᵐ w ∂(σ.prod ν : Measure Pair), Geodesics.Geometry w.2 :=
    (measurePreserving_snd (μ := (σ : Measure Line))).quasiMeasurePreserving.ae hl.geometry
  have he : mean σ ν p β = ∫ w, gain β (linearDrift p) 0 (restart α β p w)
      ∂(σ.prod ν : Measure Pair) := hd.integral_eq
  rw [he]
  unfold mean
  erw [← integral_add (hint α) hi₂]
  apply integral_congr_ae
  filter_upwards [hh,ho α,ho (more α β),restart_localized hl hi (ho β)] with w hw ha ht hr
  exact gain_add hw ha hr ht

theorem mean_add (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) (p : ℝ) (α β : Time) :
    mean σ ν p (more α β) = mean σ ν p α + mean σ ν p β := by
  apply mean_add_of hl.field (stationary hρ hl h hV α p) _ (integrable_gain hρ hl p)
  intro τ
  filter_upwards [Drift.optimized hρ hl] with w hw
  exact hw τ _ (linearDrift_lipschitz (Real.le_coe_toNNReal _))

theorem additive (f : Time → ℝ) (ha : ∀ α β, f (more α β) = f α + f β)
    (hb : ∃ C, ∀ τ : Time, τ.val ≤ 1 → |f τ| ≤ C) (τ : Time) :
    f τ = τ.val * f unitTime := by
  obtain ⟨C,hC⟩ := hb
  have h₁ : |f unitTime| ≤ C := hC unitTime le_rfl
  have h₂ := (abs_nonneg _).trans h₁
  let F : ℝ → ℝ := fun t => if ht : 0 < t then f ⟨t,ht⟩ - t * f unitTime else 0
  have h₀ : F 0 = 0 := by simp [F]
  have hF {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : F (x+y) = F x + F y := by
    rcases hx.eq_or_lt with rfl|hx
    · simp [h₀]
    rcases hy.eq_or_lt with rfl|hy
    · simp [h₀]
    have he := ha ⟨x,hx⟩ ⟨y,hy⟩
    simp only [F,dite_eq_left hx,dite_eq_left hy,dite_eq_left (add_pos hx hy)]
    unfold more at he
    rw [he]
    ring
  have hm (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : F (n*x) = n*F x := by
    induction n with
    | zero => simp [h₀]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,hF (by positivity) hx,ih,add_mul,one_mul]
  have hu : F 1 = 0 := by simp [F,unitTime]
  have hf (x : ℝ) (hx : 0 ≤ x) : |F x| ≤ 2*C := by
    have hn : F ⌊x⌋₊ = 0 := by simpa [hu] using hm 1 zero_le_one ⌊x⌋₊
    have he := hF (sub_nonneg.mpr (Nat.floor_le hx)) (Nat.cast_nonneg ⌊x⌋₊)
    rw [sub_add_cancel,hn,add_zero] at he
    rw [he]
    have hl : x-⌊x⌋₊ ≤ 1 := by linarith [Nat.lt_floor_add_one x]
    unfold F
    split
    next hd =>
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_pos hd,two_mul]
      exact add_le_add (hC _ hl)
        ((mul_le_of_le_one_left (abs_nonneg _) hl).trans h₁)
    exact (abs_zero.le.trans (by positivity))
  have hz : F τ.val = 0 := by
    by_contra hh
    obtain ⟨n,hn⟩ := exists_nat_gt (2*C/|F τ.val|)
    have he := hf (n*τ.val) (mul_nonneg (Nat.cast_nonneg _) τ.property.le)
    rw [hm _ τ.property.le,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at he
    exact ((div_lt_iff₀ (abs_pos.mpr hh)).mp hn).not_ge he
  have ht : 0 < τ.val := τ.property
  simpa only [F,dite_eq_left ht,sub_eq_zero] using hz

end
end KPZ.TiltLaw
