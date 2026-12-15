module

public import KPZ.Comparison.Perturb.Replace

@[expose] public section

namespace KPZ.Comparison.Perturb

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape Motion

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}
  {V : Set ℝ} {s₀ t₀ Δ : ℝ} {X Y : ℤ}
  {κ : ℝ≥0} {m : ℕ}
  {a' d' : ℝ} {i' o' : ℤ}
  {J : ℝ}

theorem Ready.one_direction (h₀ : Ready A R U J S n h ρ) (hl : Length h R m)
    (hS : IntegerClosed S) (hp : Pair S n h A a d a' d' i o i' o') :
    passage a' d' i' o' ρ - passage a d i o ρ ≤ 20*A*R^2*beta h := by
  have hA := h₀.compact
  have hR := h₀.cost
  have hR' := zero_lt_one.trans_le hR
  have hβ := beta_pos h
  rcases le_or_gt (d-a) (2*m:ℝ) with h₁|h₁
  · have h₂ : (n:ℝ) ≤ (8*A*R)*h := by
      apply hp.original.long.trans
      linarith only [mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hA),
        mul_le_mul_of_nonneg_left hl.high (zero_le_one.trans hA)]
    have h₃ := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 8) hA) hR
    have h₄ := compare_beta (zero_lt_one.trans_le hl.scale) (zero_lt_one.trans_le h₀.size) h₃ h₂
    have h₅ := zero_lt_one.trans_le hA
    linarith only [mul_le_mul_of_nonneg_left h₄ hR'.le,(abs_le.mp (h₀.short hp.original)).1,
      (abs_le.mp (h₀.short hp.changed)).2,show 0 ≤ A*R^2*beta h by positivity]
  let e := a+(m:ℝ)
  let f := d-(m:ℝ)
  have he : e ∈ S := by simpa [e] using hS a hp.original.start m
  have hf : f ∈ S := by simpa [f,sub_eq_add_neg] using hS d hp.original.finish (-(m:ℤ))
  have h₃ : e < f := by unfold e f; linarith
  have h₄ : a < e := by unfold e; linarith only [hl.one]
  have h₅ : f < d := by unfold f; linarith only [hl.one]
  have h₆ : h ≤ duration a d := by
    rw [← NNReal.coe_le_coe,span hp.original.time.le]
    linarith only [h₁,hl.away,hl.one]
  have h₇ : R ≤ duration a d := by
    rw [span hp.original.time.le]
    have ht := hl.self.long
    rw [NNReal.coe_natCast] at ht
    linarith only [h₁,ht,hl.one]
  have hh := Problem.fixed hp.original (h₀.old hp.original h₆ h₇)
  obtain ⟨j,k,h₈⟩ := split hh h₀.coherent he hf h₄ h₅ h₃
  apply (h₀.replace hl hp hh h₈ (by unfold e; ring) (by unfold f; ring) h₃).trans
  linarith only [le_mul_of_one_le_left (by positivity : 0 ≤ R^2*beta h) hA]

theorem Ready.both (h₀ : Ready A R U J S n h ρ) (hh : 1 ≤ h)
    (hS : IntegerClosed S) (hp : Pair S n h A a d a' d' i o i' o') :
    |passage a' d' i' o' ρ - passage a d i o ρ| ≤ 20*A*R^2*beta h := by
  obtain ⟨m,hl⟩ := length_exists hh h₀.cost
  exact abs_sub_le_iff.mpr ⟨h₀.one_direction hl hS hp,h₀.one_direction hl hS hp.symm⟩

def Perturbed (A D G : ℝ) (S : Set ℝ) (n : ℝ≥0) (r : ℝ) (ρ : Timeline) :=
  ∀ {h : ℝ≥0} {a d a' d' : ℝ} {i o i' o' : ℤ}, 1 ≤ h →
    Pair S n h A a d a' d' i o i' o' →
    |passage a' d' i' o' ρ - passage a d i o ρ| ≤ D*bracket n h r^G*beta h

end
end KPZ.Comparison.Perturb
