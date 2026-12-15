module

public import KPZ.Later.Windows
public import KPZ.Panels.Optimizer

@[expose] public section

namespace KPZ.Later

open MeasureTheory Set Filter Penalty Road Local Junction
open scoped Classical
noncomputable section

variable {d c : Setup} {i j k t : ℤ} {ω : Inputs} {n m : ℕ}
variable {Λ : ℕ} {ε η C : ℝ} {z : Environment} {r : Route}

theorem cost_probability (hΛ : 0 < Λ) (i : ℤ) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (inputs Λ).real {ω |
      ε*n < v Λ * (tau Λ:ℝ) * n - gain Λ (Penalty.window ω.1 i n) 0 0} ≤ η := by
  have ht := tau_real_pos hΛ
  have h := Panels.arrival_probability hΛ (show |(0:ℝ)| < (Λ:ℝ)^10 by rw [abs_zero]; positivity)
    (div_pos hε ht) hη
  filter_upwards [h,eventually_gt_atTop 0] with n hn hn'
  let A := {b : Penalty.Block n | ε/(tau Λ:ℝ) ≤
    |gain Λ b 0 0/(n*(tau Λ:ℝ)) - v Λ|}
  have hm : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
  have he := ((world_window Λ i n).comp (Road.bits_law Λ)).measureReal_preimage hm.nullMeasurableSet
  simp only [Panels.arrival,zero_mul,Int.floor_zero] at hn
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (he.le.trans hn)
  intro ω hω
  set y := gain Λ (Penalty.window ω.1 i n) 0 0
  change ε*n < v Λ * (tau Λ:ℝ) * n - y at hω
  change ε/(tau Λ:ℝ) ≤ |y/(n*(tau Λ:ℝ)) - v Λ|
  apply le_trans _ (neg_le_abs _)
  rw [neg_sub,le_sub_comm,div_le_iff₀ (by positivity)]
  field_simp
  linarith only [hω]

def padding (Λ m : ℕ) := (v Λ * (tau Λ:ℝ) + Λ)*m

theorem short_cost (hz : ∀ a d, potential Λ (Penalty.advance a d) z - potential Λ a z ≤
    cost Λ a d z) (i : ℤ) {x y : ℤ} (he : (y-x).natAbs ≤ m) :
    potential Λ (i+m,y) z - potential Λ (i,x) z ≤ padding Λ m := by
  obtain ⟨w,hw,_⟩ := gain_attained Λ (Penalty.window z i m) he
  have hh := potential_word hz (i,x) w
  simp only [hw] at hh
  unfold padding
  linarith only [hh,(reward_bounds Λ (Penalty.window z i m) x w).1]

theorem mark_bound (hΛ : 0 < Λ) (h : ∀ ω t, |r.site ω t| ≤ (m:ℤ))
    (hn : m+m ≤ n) :
    ∀ᵐ ω ∂inputs Λ, r.mark Λ n ω - r.mark Λ 0 ω ≤ 2*padding Λ m +
      (v Λ * (tau Λ:ℝ) * (n-(m+m):ℕ) -
        gain Λ (Penalty.window ω.1 m (n-(m+m))) 0 0) := by
  let b := n-(m+m)
  have h₀ := potential_gain hΛ (n := b) (m,0) (y := 0) (by simp)
  filter_upwards [(Road.bits_law Λ).quasiMeasurePreserving.ae h₀,
    (Road.bits_law Λ).quasiMeasurePreserving.ae (potential_steps hΛ)] with ω hc hz
  have h₁ : (0-r.site ω 0).natAbs ≤ m := by
    rw [zero_sub,Int.natAbs_neg,← Int.ofNat_le,Int.natCast_natAbs]
    exact h ω 0
  have h₂ : (r.site ω n-0).natAbs ≤ m := by
    rw [sub_zero,← Int.ofNat_le,Int.natCast_natAbs]
    exact h ω n
  have ha := short_cost hz 0 h₁
  have hb := short_cost hz ((m:ℤ)+b) h₂
  rw [zero_add] at ha
  rw [show (m:ℤ)+b+m = n by unfold b; omega] at hb
  change potential Λ ((m:ℤ)+b,0) ω.1 - potential Λ (m,0) ω.1 ≤
    v Λ * (tau Λ:ℝ) * b - gain Λ (Penalty.window ω.1 m b) 0 0 at hc
  unfold Route.mark
  unfold b at *
  linarith only [ha,hb,hc]

theorem mark_probability (hΛ : 0 < Λ) (h : ∀ ω t, |r.site ω t| ≤ (m:ℤ))
    (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (inputs Λ).real {ω | ε*n < r.mark Λ n ω - r.mark Λ 0 ω} ≤ η := by
  have hp : Tendsto (fun n : ℕ => n-(m+m)) atTop atTop := by
    exact tendsto_atTop.2 fun a => (eventually_ge_atTop (a+(m+m))).mono fun n hn => by
      omega
  have he := tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*padding Λ m/(ε/2))
  filter_upwards [hp.eventually (cost_probability hΛ m (half_pos hε) hη),
    eventually_ge_atTop (m+m),he] with n hn hnm hd
  have hh : 2*padding Λ m ≤ (n:ℝ)*(ε/2) := (div_le_iff₀ (half_pos hε)).mp hd
  apply le_trans _ hn
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [mark_bound hΛ h hnm] with ω hω
  have ht := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le n (m+m))) (half_pos hε).le
  intro hi
  change ε*n < r.mark Λ n ω - r.mark Λ 0 ω at hi
  change ε/2*((n-(m+m):ℕ):ℝ) < v Λ * (tau Λ:ℝ) * (n-(m+m):ℕ) -
    gain Λ (Penalty.window ω.1 m (n-(m+m))) 0 0
  linarith only [hω,ht,hi,hh]

theorem end_probability (c d : Setup) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (inputs c.Λ).real {ω |
      ε*N*c.β < (path d).mark c.Λ ↑(N*c.f.layers) ω - (path d).mark c.Λ 0 ω} ≤ η := by
  let m := (5*d.f.drift).toNat
  have h : ∀ ω t, |(path d).site ω t| ≤ (m:ℤ) :=
    fun ω t => (confined d ω t).trans (by unfold m; omega)
  have hc : (0:ℝ) < c.f.layers := Nat.cast_pos.mpr c.layers
  have ha : Tendsto (fun n : ℕ => n*c.f.layers) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun _ => Nat.le_mul_of_pos_right _ c.layers) tendsto_id
  filter_upwards [ha.eventually (mark_probability c.valid h
    (div_pos (mul_pos hε c.positive) hc) hη)] with N hN
  have he : ε*N*c.β = ε*c.β/c.f.layers*((N*c.f.layers:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    field_simp
  rw [he]
  exact hN

end
end KPZ.Later
