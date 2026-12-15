module

public import KPZ.Recovery.Tail
public import KPZ.Panels.Optimizer

@[expose] public section

namespace KPZ.Recovery

open MeasureTheory Set Filter Topology Penalty Road Local Junction Hull Panels
open scoped Classical
noncomputable section

variable {U : Ultrafilter ℕ} {C : ℕ → Setup} {J P T : ℕ}
  {κ K D h L ε η u : ℝ} {c : Setup} {ω : Inputs}

open Tests

variable {v : ℕ → ℝ}

def Feasible (C : ℕ → Setup) (v : ℕ → ℝ) (D : ℝ) (n : ℕ) :=
  |pace (C n)*v n| < ((C n).Λ:ℝ)^10 ∧ penalty (C n) (v n) ≤ D

def best (C : ℕ → Setup) (v : ℕ → ℝ) (n N : ℕ) := optimizer (C n) (v n) N

theorem cost (hd : ∀ᶠ n in (U:Filter ℕ), Feasible C v D n) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n in (U:Filter ℕ), ∀ᶠ N : ℕ in atTop,
      (inputs (C n).Λ).real {ω | (D+ε)*N < payment (C n) (best C v n N ω) N ω} ≤ η := by
  filter_upwards [hd] with n hn
  filter_upwards [optimizer_price _ hn.1 hε hη] with N hN
  apply le_trans _ hN
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  exact (mul_le_mul_of_nonneg_right (add_le_add_left hn.2 ε) (Nat.cast_nonneg N)).trans_lt hω

theorem eligible (hd : ∀ᶠ n in (U:Filter ℕ), Feasible C v D n) :
    ∀ η > (0:ℝ), ∀ᶠ n in (U:Filter ℕ), ∀ᶠ N : ℕ in atTop,
      (inputs (C n).Λ).real {ω | ¬ Eligible (C n) 0 (D+1) N ω (best C v n N ω)} ≤ η := by
  intro η hη
  filter_upwards [cost hd zero_lt_one hη] with n hn
  filter_upwards [hn] with N hN
  apply le_trans _ hN
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  exact lt_of_not_ge fun he => hω ⟨optimizer_steps _ _ _ _,
    by simp [atRow,Panels.layer,best,optimizer_start],he⟩

theorem end_row (hu : |pace c*u| < (c.Λ:ℝ)^10) (N : ℕ) (ω : Inputs) :
    displacement c (optimizer c u N ω) N = ⌊u*N⌋ := by
  rw [displacement,atRow,optimizer_end c hu,Int.mul_cast_floor_div_cancel_of_pos c.drift]
  simp [atRow,Panels.layer,optimizer_start]

theorem tilt_error (h x : ℝ) : h*x ≤ h*⌊x⌋ + |h| := by
  have hn := sub_nonneg.mpr (Int.floor_le x)
  have hu : x-⌊x⌋ ≤ 1 := by linarith only [Int.lt_floor_add_one x]
  have hh := mul_le_mul (le_abs_self h) hu hn (abs_nonneg h)
  linarith only [hh]

theorem support_at (hs : Spacing J P) (hκ : 0 < κ)
    (hK : Supports (U:Filter ℕ) C P κ K) (h₀ : (0,0) ∈ attainable (U:Filter ℕ) C P)
    (hd : ∀ᶠ n in (U:Filter ℕ), Feasible C v D n)
    (hl : Supports (U:Filter ℕ) C P h L) (hε : 0 < ε) :
    ∀ᶠ n in (U:Filter ℕ), h*v n-D ≤ L+3*ε := by
  have hp : (0:ℝ) < 1/3 := by norm_num
  have ht : 0 < Panels.radius P := by unfold Panels.radius margin; omega
  have hx := trace_tail hs ht hκ hK h₀ (best C v) (eligible hd) (4*J)
  have hl' := long_price hs hκ hK hl _ (eligible hd) hx hε hp
  filter_upwards [hd,cost hd hε hp,hl'] with n hn h₁ h₂
  obtain ⟨N,⟨h₁,h₂⟩,hb,hN⟩ := ((h₁.and h₂).and
    ((eventual_small |h| hε).and (eventually_gt_atTop 0))).exists
  have h₃ := (measureReal_union_le _ _).trans (add_le_add h₁ h₂)
  by_contra! hg
  have h₄ : (inputs (C n).Λ).real univ ≤ (1:ℝ)/3+1/3 := by
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h₃
    intro ω _
    simp only [mem_union,mem_ofPred_eq,best,end_row hn.1]
    by_cases hw : (D+ε)*N < payment (C n) (optimizer (C n) (v n) N ω) N ω
    · exact Or.inl hw
    have hp' := mul_lt_mul_of_pos_right hg (Nat.cast_pos.mpr hN)
    exact Or.inr (by linarith only [hp',hw,hb,tilt_error h (v n*N)])
  rw [probReal_univ] at h₄
  norm_num at h₄

end
end KPZ.Recovery
