module

public import KPZ.Comparison.Motion.Localization

@[expose] public section

namespace KPZ.Range

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals
open Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {s : ℝ≥0} {C p r D A U H G R q v d t : ℝ} {i j o : ℤ} {S : Set ℝ}
  {ω : Slice} {ρ : Timeline} {B : Box} {m k : ℕ} {w : List Move}

def Safe (s : ℝ≥0) (C p r : ℝ) (ω : Slice) :=
  ∀ x y : ℤ, |(x:ℝ)| ≤ spatialWidth s → passageScore x y ω ≠ ⊥ →
    0 ≤ 1 + Q0 s x y ω / beta s + C*r^p ∧
    ∀ B : Box, (∀ z : ℤ, |(z:ℝ)| ≤ C*(1 + Q0 s x y ω / beta s + C*r^p)*spatialWidth s → z ∈ B) →
      ∃ k, Leg (ω B) x y k ∧ Q0 s x y ω = speed*s-k

def Bounded (s : ℝ≥0) (C p r : ℝ) (ω : Slice) :=
  ∀ x : ℤ, |(x:ℝ)| ≤ spatialWidth s → ∀ B : Box, ∀ w : List Move, Path (ω B) x w →
    0 ≤ 1 + (speed*s-score w) / beta s + C*r^p ∧
    ∀ u v, w = u++v →
      |(endpoint x u:ℝ)| ≤ C*(1 + (speed*s-score w) / beta s + C*r^p)*spatialWidth s

def charge (s : ℝ≥0) (C p r q : ℝ) := 1 + q/beta s + C*r^p

structure Track (s : ℝ≥0) (R q : ℝ) (S : Set ℝ) (ρ : Timeline) (x y : ℤ) : Prop where
  start : Near s R x
  finish : Near s R y
  interior : ∀ u ∈ S, 0 < u → u < s → ∀ j,
    reaches false (ρ (0,u)) x j → reaches false (ρ (u,s)) j y →
    passage 0 u x j ρ + passage u s j y ρ ≤ q → Near s R j

def Tracks (s : ℝ≥0) (C p r : ℝ) (S : Set ℝ) (ρ : Timeline) :=
  ∀ x y : ℤ, |(x:ℝ)| ≤ spatialWidth s → reaches false (ρ (0,s)) x y →
    ∀ q : ℝ, passage 0 s x y ρ ≤ q →
      0 ≤ charge s C p r q ∧ Track s (C*charge s C p r q) q S ρ x y

theorem charge_bound (hr : 1 ≤ r)
    (hC : D+1 ≤ C) (hD : 0 ≤ D) (hq : -(D*r^p*beta s) ≤ q) :
    r^p ≤ charge s C p r q ∧ q ≤ charge s C p r q * beta s := by
  have hb := beta_pos s
  have hr' := zero_lt_one.trans_le hr
  have hc : 0 < C := by linarith
  constructor
  · have h := (le_div_iff₀ hb).mpr (by rwa [neg_mul] : -(D*r^p)*beta s ≤ q)
    unfold charge
    linarith only [h,mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ r^p)]
  · rw [← div_le_iff₀ hb,charge]
    linarith only [show 0 ≤ C*r^p by positivity]

theorem larger {q ε : ℝ} (h : Master q ε C p S s r ρ) (hv : r ≤ v) :
    Master q ε C p S s v ρ := by
  intro a d ha hd h₁ h₂ h₃ x y U hu
  have hw (i : ℤ) : Comparison.Shape.weight s (spanScale a d) i r ≤
      Comparison.Shape.weight s (spanScale a d) i v := by
    unfold Comparison.Shape.weight
    gcongr
  exact h ha hd h₁ h₂ h₃ x y U (hu.imp (fun e => (hw _).trans e) (fun e => (hw _).trans e))

theorem charge_pow (hp : 0 < p) (hr : 1 ≤ r)
    (hC : D+1 ≤ C) (hD : 0 ≤ D) (hq : -(D*r^p*beta s) ≤ q) :
    ∃ v : ℝ, r ≤ v ∧ charge s C p r q = v^p ∧ q ≤ v^p*beta s := by
  obtain ⟨h₁,h₂⟩ := charge_bound hr hC hD hq
  have h₃ := zero_le_one.trans hr
  have h₄ := (rpow_nonneg h₃ _).trans h₁
  let u := (charge s C p r q)^p⁻¹
  have hu : u^p = charge s C p r q := by
    unfold u
    rw [← rpow_mul h₄,inv_mul_cancel₀ hp.ne',rpow_one]
  refine ⟨u,?_,hu.symm,hu.symm ▸ h₂⟩
  have hv := rpow_le_rpow (rpow_nonneg h₃ _) h₁ (inv_nonneg.mpr hp.le)
  rwa [← rpow_mul h₃,mul_inv_cancel₀ hp.ne',rpow_one] at hv

end
end KPZ.Range
