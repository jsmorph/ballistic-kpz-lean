module

public import KPZ.RoadLower.Eligible

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open Penalty Road Barrier ProbabilityTheory Activation
open scoped Witness Classical

variable {Λ k m n r R : ℕ} {h l : ℤ} {D : Box} {S : Finset Point}
  {ω η : Inputs} {f g : Route} {v : Option D} {u : Fin k → Option D}
  {ρ W E a b C p : ℝ} {Z Z' : Environment} {X : ℤ → ℤ}

def difference (Λ : ℕ) (Z Z' : Environment) (X : ℤ → ℤ) (h : ℤ) (n : ℕ) :=
  travel Λ Z X h n -
    (potential Λ (h+n,X (h+n)) Z' - potential Λ (h,X h) Z')

theorem difference_nonneg (hX : ∀ i, |X (i+1)-X i| ≤ 1)
    (hz : Dual Λ Z') (he : Z ≤ Z') (h : ℤ) (n : ℕ) :
    0 ≤ difference Λ Z Z' X h n :=
  sub_nonneg.mpr ((travel_bound X hX hz h n).trans (travel_mono (fun i _ _ => he i _) _))

theorem difference_add (Λ : ℕ) (Z Z' : Environment) (X : ℤ → ℤ) (h : ℤ) (m n : ℕ) :
    difference Λ Z Z' X h (m+n) =
      difference Λ Z Z' X h m + difference Λ Z Z' X (h+m) n := by
  unfold difference
  rw [travel_add,Nat.cast_add,← add_assoc]
  ring

theorem difference_sub (hX : ∀ i, |X (i+1)-X i| ≤ 1)
    (hz : Dual Λ Z') (he : Z ≤ Z') (hl : l ≤ h) (hl' : h+m ≤ l+n) :
    difference Λ Z Z' X h m ≤ difference Λ Z Z' X l n := by
  let s := (h-l).toNat
  have ht : l+s=h := by unfold s; omega
  rw [show n=s+(m+(n-s-m)) by omega,difference_add,ht,difference_add]
  exact (le_add_of_nonneg_right (difference_nonneg hX hz he _ _)).trans
    (le_add_of_nonneg_left (difference_nonneg hX hz he _ _))

theorem difference_sum (Λ : ℕ) (Z Z' : Environment) (X : ℤ → ℤ) (h : ℤ) (m k : ℕ) :
    ∑ i : Fin k, difference Λ Z Z' X (time h m i.val) m = difference Λ Z Z' X h (k*m) := by
  let d (i : ℕ) := difference Λ Z Z' X (time h m i) m
  change ∑ i : Fin k, d i.val = _
  rw [Fin.sum_univ_eq_sum_range]
  induction k with
  | zero => simp [difference]
  | succ k ih => rw [Finset.sum_range_succ,ih,Nat.succ_mul,difference_add]; rfl

theorem reward_difference (hz : Dual Λ η.1) (he : ω.1 ≤ η.1)
    (hr : (2:ℝ)*r ≤ W) (hW : 0 < W) (f : Route)
    (hη : η ∈ marked Λ m R D h W E v) :
    reward Λ m r W E h f ω v * (E/2) ≤ difference Λ ω.1 η.1 (f.site ω) h m := by
  have hn := difference_nonneg (f.steps ω) hz he h m
  cases v with
  | none => simpa [reward] using hn
  | some z =>
    rw [reward]
    split
    next hh =>
      obtain ⟨hm,hw⟩ := hh
      have ht : |(f.site ω h:ℝ)-z|+(W/4) < W := by
        have h₁ : |(z.val:ℝ)-f.site ω h| ≤ r := by
          simpa using (Nat.cast_le (α := ℝ)).mpr (mem_window.mp hw)
        rw [abs_sub_comm]
        linarith only [h₁,hr,hW]
      have h₁ := arch_exchange hz he (fun i _ _ => f.steps ω i) hm ht
        (show η ∈ Arch Λ (KPZ.window z R) h m z W E from hη)
      unfold difference
      linarith only [h₁]
    simpa using hn

theorem exchange_many (hz : Dual Λ η.1) (hr : (2:ℝ)*r ≤ W) (hW : 0 < W)
    (he : Raised S ω η) (ht : ∀ p ∈ S, g.Avoids p)
    (ha : f.site ω l = g.site ω l) (hb : f.site ω (l+n) = g.site ω (l+n))
    (hl : l ≤ h) (hl' : h+↑(k*m:ℕ) ≤ l+n)
    (hη : η ∈ jointly (fun i : Fin k => marked Λ m R D (time h m i.val) W E) u) :
    count Λ m r W E h f u ω * (E/2) ≤ g.defect Λ l n η + (f.charge Λ l n ω - g.charge Λ l n ω) := by
  have hu := he.routes ht Λ n l
  unfold count
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun i _ => reward_difference hz he.mono hr hW f
    (Set.mem_iInter.mp hη i))).trans ?_
  rw [difference_sum]
  refine (difference_sub (f.steps ω) hz he.mono hl hl').trans ?_
  rw [difference,ha,hb,Route.defect,hu.2,Route.mark,Route.mark,hu.1,Route.charge,Route.charge]
  linarith

theorem dual_good (hΛ : 0 < Λ) :
    ∃ U : Set Inputs, MeasurableSet U ∧ (inputs Λ).real U = 0 ∧ ∀ η ∉ U, Dual Λ η.1 := by
  have h : ∀ᵐ η ∂inputs Λ, Dual Λ η.1 :=
    (Road.bits_law Λ).quasiMeasurePreserving.ae (potential_steps hΛ)
  let V := {η : Inputs | ¬Dual Λ η.1}
  have hv : inputs Λ V = 0 := h
  refine ⟨toMeasurable (inputs Λ) V,measurableSet_toMeasurable _ _,?_,?_⟩
  · simp [Measure.real,hv]
  exact fun η hη => Classical.byContradiction fun he => hη (subset_toMeasurable _ V he)

theorem defect_bad (hΛ : 0 < Λ) (f : Route) (l : ℤ) (n : ℕ) (a : ℝ) :
    a*(inputs Λ).real {ω | a ≤ f.defect Λ l n ω} ≤ f.budget Λ l n :=
  mul_meas_ge_le_integral_of_nonneg (f.defect_nonneg hΛ l n) (f.defect_regular Λ l n).2 a

theorem defect_transfer (hz : Dual Λ η.1) (hr : (2:ℝ)*r ≤ W) (hW : 0 < W)
    (he : Raised S ω η) (ht : ∀ p ∈ S, g.Avoids p)
    (ha : f.site ω l = g.site ω l) (hb : f.site ω (l+n) = g.site ω (l+n))
    (hl : l ≤ h) (hl' : h+↑(k*m:ℕ) ≤ l+n)
    (hη : η ∈ jointly (fun i : Fin k => marked Λ m R D (time h m i.val) W E) u)
    (hp : 0 < ρ) (hE : 0 < E)
    (hc : a ≤ ρ*count Λ m r W E h f u ω)
    (hf : f.defect Λ l n ω ≤ (a/ρ)*(E/4)) (hg : 0 ≤ g.defect Λ l n ω) :
    (a/ρ)*(E/4) ≤ g.defect Λ l n η := by
  have h₁ := exchange_many hz hr hW he ht ha hb hl hl' hη
  have h₂ : f.charge Λ l n ω - g.charge Λ l n ω ≤ (a/ρ)*(E/4) := by
    rw [Route.defect,Route.mark,Route.mark,ha,hb] at hf
    rw [Route.defect,Route.mark,Route.mark] at hg
    linarith only [hf,hg]
  have h₃ := mul_le_mul_of_nonneg_right ((div_le_iff₀' hp).mpr hc) hE.le
  linarith only [h₁,h₂,h₃]

end
end KPZ.RoadLower
