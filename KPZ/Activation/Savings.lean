module

public import KPZ.Activation.Threshold
public import KPZ.Junction.SavingTail

@[expose] public section

namespace KPZ.Activation

open MeasureTheory ProbabilityTheory Set Penalty Road Local Filter Junction
open scoped Classical
noncomputable section

variable {c : Setup} {J P T k m : ℕ} {a b C η δ : ℝ} {r : ℕ} {A : Set Inputs}
  {S : Set Point} {z : Fin k → Fin m → Point}

def support (c : Setup) (P T : ℕ) (x : Point) :=
  box c.f (c.base x) (savingRadius P T)

def hit (c : Setup) (P T r : ℕ) (x : Point) := {ω | r ≤ c.saving P T x ω}

theorem savings_squares (c : Setup) (r : ℕ)
    (hi : ∀ i j, support c P T (z i j) ⊆ S)
    (hd : Pairwise fun u v : Fin k × Fin m =>
      2*savingRadius P T < Lattice.distance (z u.1 u.2) (z v.1 v.2)) :
    Squares c.Λ S (fun i j => support c P T (z i j)) (fun i j => hit c P T r (z i j))
      ((inputs c.Λ).real (hit c P T r 0)) where
  events i j := ⟨measurableSet_le measurable_const (c.saving_measurable P T (z i j)),
    (c.saving_uses P T (z i j)).comp (fun y => r ≤ y)⟩
  inside := hi
  separate := fun _ _ hn => c.base_disjoint (hd hn)
  prob i j := c.saving_same P T (z i j) 0 r

theorem frequent_lower (hr : 0 < r)
    (hf : Trace.Frequent (inputs c.Λ) (c.saving P T) (exponent k) r) :
    (1:ℝ)/r^4 ≤ (inputs c.Λ).real (hit c P T r 0) := by
  obtain ⟨y,hy⟩ := hf
  rw [c.saving_same P T y 0] at hy
  refine le_trans ?_ hy
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have he : exponent k ≤ 1 := by
    unfold exponent
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [one_div,← Real.rpow_natCast (r:ℝ) 4,← Real.rpow_neg (Nat.cast_nonneg r),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg r)]
  apply Real.rpow_le_rpow_of_exponent_le hr'
  push_cast
  linarith

def Connects (c : Setup) (P T r : ℕ) (x : Fin k → Point) (A : Set Inputs) (δ C : ℝ) :=
  ∃ (B : Set Inputs) (V : Set Point) (D : Fin k → Set Inputs) (U : Fin k → Set Point),
    Event V B ∧ (∀ i, Disjoint (support c P T (x i)) V) ∧ (inputs c.Λ).real B ≤ δ ∧
    (∀ i, Event (U i) (D i)) ∧ (∀ i j, j ≠ i → Disjoint (support c P T (x j)) (U i)) ∧
    (∀ i, (inputs c.Λ).real (D i) ≤ C/(r:ℝ)^12) ∧
    ∀ ω, (∀ i, r ≤ c.saving P T (x i) ω) → ω ∉ B → (∀ i, ω ∉ D i) → ω ∈ A

theorem saving_trial (hs : Spacing J P) (ht : 0 < T) (hk : 0 < k)
    (ha : 0 < a) (hb : 0 < b) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : ℝ, ∀ᶠ r : ℕ in atTop, ∀ c : Setup,
      Trace.Frequent (inputs c.Λ) (c.saving P T) (exponent k) r →
      ∀ {m : ℕ} {z : Fin k → Fin m → Point} {S : Set Point} {A : Set Inputs},
      a*r^2 ≤ (m:ℝ) → (m:ℝ) ≤ b*r^2 → MeasurableSet A →
      (∀ i j, support c P T (z i j) ⊆ S) →
      (Pairwise fun u v : Fin k × Fin m =>
        2*savingRadius P T < Lattice.distance (z u.1 u.2) (z v.1 v.2)) →
      (∀ v : Fin k → Fin m, Connects c P T r (fun i => z i (v i)) A δ C) →
      (inputs c.Λ).real (low c.Λ S A (threshold r)) ≤ η := by
  have hM := savingBound_pos J P T
  obtain ⟨δ,hd,hd'⟩ := threshold_conditional hk ha (mul_pos hb hM).le hη
  refine ⟨δ,hd,fun C => ?_⟩
  have hu := (tendsto_pow_atTop (by decide : 8 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually hd',
    (hu.const_mul_atTop hd).eventually (eventually_ge_atTop C)] with r hr hδ hC
    c hf m z S A hm hm' hA hi hsep hc
  have h₀ := frequent_lower hr hf
  obtain ⟨y,hy⟩ := hf
  rw [c.saving_same P T y 0] at hy
  have sq := savings_squares c r hi hsep
  refine hδ sq hA hm ?_ hy fun v => ?_
  · have h₁ := c.saving_tail hs ht 0 (Nat.cast_pos.mpr hr)
    exact (mul_le_mul hm' h₁ measureReal_nonneg (by positivity)).trans_eq (by field_simp)
  obtain ⟨B,V,D,U,hB,hV,hb',hD,hU,hf',hx⟩ := hc v
  refine sq.miss v hB hV hb' hD hU (fun i => (hf' i).trans ?_) hx
  change C ≤ δ * (r:ℝ)^8 at hC
  apply le_trans _ (mul_le_mul_of_nonneg_left h₀ hd.le)
  exact (div_le_div_of_nonneg_right hC (by positivity : (0:ℝ) ≤ (r:ℝ)^12)).trans_eq
    (by field_simp)

end
end KPZ.Activation
