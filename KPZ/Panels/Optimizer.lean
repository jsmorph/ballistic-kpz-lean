module

public import KPZ.Panels.Basic
public import KPZ.Road.Box
public import KPZ.MeshSpeed

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Junction Tests

def arrival (Λ : ℕ) (w : ℝ) (n : ℕ) := ⌊w*(n*(tau Λ:ℝ))⌋

variable {Λ n N : ℕ} {w ε η u : ℝ}

theorem arrival_bound (hΛ : 0 < Λ) (hw : |w| < (Λ:ℝ)^10) (n : ℕ) :
    (arrival Λ w n).natAbs ≤ n := by
  have hh := mul_le_mul_of_nonneg_left ((velocity_lt_iff hΛ).mpr hw).le
    (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_one] at hh
  have h₁ : |w*(n*(tau Λ:ℝ))| ≤ n := by
    rw [mul_left_comm,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact hh
  obtain ⟨hl,hu⟩ := abs_le.mp h₁
  have h₂ : -(n:ℤ) ≤ ⌊w*(n*(tau Λ:ℝ))⌋ := Int.le_floor.mpr (by push_cast; exact hl)
  have h₃ : ⌊w*(n*(tau Λ:ℝ))⌋ ≤ (n:ℤ) := by
    exact_mod_cast (Int.floor_le _).trans hu
  unfold arrival
  omega

def winnerPath (Λ n : ℕ) {x : ℤ} (hx : x.natAbs ≤ n) (ω : Inputs) (i : ℤ) :=
  loc (winner Λ hx hx (record n (Penalty.window ω.1 0 n))) (min i.toNat n)

theorem winnerPath_steps {x : ℤ} (hx : x.natAbs ≤ n) (Λ : ℕ) (ω : Inputs) :
    steps (winnerPath Λ n hx ω) := by
  intro i
  unfold winnerPath
  by_cases h : 0 ≤ i ∧ i.toNat < n
  · rw [min_eq_left (show (i+1).toNat ≤ n by omega),min_eq_left h.2.le,
      show (i+1).toNat = i.toNat+1 by omega]
    exact loc_step_abs _ h.2
  rw [show min (i+1).toNat n = min i.toNat n by omega,sub_self,abs_zero]
  norm_num

theorem winnerPath_travel {x : ℤ} (hx : x.natAbs ≤ n) (Λ : ℕ) (ω : Inputs) :
    Road.travel Λ ω.1 (winnerPath Λ n hx ω) 0 n =
      v Λ*(tau Λ:ℝ)*n - gain Λ (Penalty.window ω.1 0 n) 0 x := by
  have hw := travel_word Λ ω.1 (winnerPath Λ n hx ω) 0 0
    (winner Λ hx hx (record n (Penalty.window ω.1 0 n)))
    (by intro i hi; simp [winnerPath,hi])
  rw [hw,(winner_spec Λ hx hx _).2.2,bridge_full Λ _ le_rfl]

def optimizer (c : Setup) (u : ℝ) (N : ℕ) (ω : Inputs) : ℤ → ℤ :=
  if h : |pace c*u| < (c.Λ:ℝ)^10 then
    winnerPath c.Λ _ (arrival_bound c.valid h (N*c.f.layers)) ω
  else fun _ => 0

theorem optimizer_steps (c : Setup) (u : ℝ) (N : ℕ) (ω : Inputs) :
    steps (optimizer c u N ω) := by
  unfold optimizer
  split
  · exact winnerPath_steps _ _ _
  simp [steps]

theorem optimizer_start (c : Setup) (u : ℝ) (N : ℕ) (ω : Inputs) :
    optimizer c u N ω 0 = 0 := by
  unfold optimizer
  split <;> simp [winnerPath]

theorem arrival_eq (c : Setup) (u : ℝ) (N : ℕ) :
    arrival c.Λ (pace c*u) (N*c.f.layers) = ⌊u*N*c.f.drift⌋ := by
  have ht := tick_pos c
  rw [arrival,Nat.cast_mul,mul_assoc _ (c.f.layers:ℝ)]
  change ⌊pace c*u*(N*tick c)⌋ = _
  rw [pace]
  congr 1
  field_simp

theorem optimizer_end (c : Setup) (hu : |pace c*u| < (c.Λ:ℝ)^10) (N : ℕ) (ω : Inputs) :
    optimizer c u N ω (layer c N) = ⌊u*N*c.f.drift⌋ := by
  rw [optimizer,dite_eq_left hu,← arrival_eq c u N]
  have ht : (layer c N).toNat = N*c.f.layers := by rw [layer,← Nat.cast_mul,Int.toNat_natCast]
  rw [winnerPath,ht,min_self,loc_last]
  exact (winner_spec _ _ _ _).1

theorem optimizer_measurable (c : Setup) (u : ℝ) (N : ℕ) :
    Measurable (optimizer c u N) := by
  apply Measurable.of_eval
  intro i
  unfold optimizer
  by_cases hu : |pace c*u| < (c.Λ:ℝ)^10
  · simp only [dite_eq_left hu,winnerPath]
    have hm := (measurable_record (N*c.f.layers) (N*c.f.layers)).comp
      ((world_window c.Λ 0 _).comp (Road.bits_law c.Λ)).measurable
    exact Measurable.comp (g := fun b =>
      loc (winner c.Λ (arrival_bound c.valid hu _) (arrival_bound c.valid hu _) b)
        (min i.toNat (N*c.f.layers))) Measurable.of_discrete hm
  simp only [dite_eq_right hu]
  exact measurable_const

theorem arrival_limit (hΛ : 0 < Λ) (w : ℝ) :
    Tendsto (fun n : ℕ => (arrival Λ w n:ℝ)/(n*(tau Λ:ℝ))) atTop (𝓝 w) := by
  have hτ := tau_real_pos hΛ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (1/(ε*(tau Λ:ℝ))))] with n hn h
  have h' := (div_lt_iff₀ (by positivity)).mp h
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,
    lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  unfold arrival
  constructor <;> linarith only [h',Int.floor_le (w*(n*(tau Λ:ℝ))),
    Int.lt_floor_add_one (w*(n*(tau Λ:ℝ)))]

theorem arrival_probability (hΛ : 0 < Λ) (hw : |w| < (Λ:ℝ)^10)
    (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (law Λ n).real {z |
      ε ≤ |gain Λ z 0 (arrival Λ w n)/(n*(tau Λ:ℝ)) - Penalty.shape Λ w|} ≤ η := by
  obtain ⟨q,hq,hq'⟩ := exists_between hw
  have hx : ∀ᶠ n : ℕ in atTop, |(arrival Λ w n:ℝ)| ≤ q*(n*(tau Λ:ℝ)) := by
    filter_upwards [(arrival_limit hΛ w).abs.eventually (gt_mem_nhds hq),
      eventually_gt_atTop 0] with n h hn
    have hτ := tau_real_pos hΛ
    rw [abs_div,abs_of_pos (show 0 < (n:ℝ)*(tau Λ:ℝ) by positivity),
      div_lt_iff₀ (by positivity)] at h
    exact h.le
  have hp := mesh_interior_probability hΛ hq' _ hx (half_pos hε)
  have hu := (shape_continuousAt hΛ hw).tendsto.comp (arrival_limit hΛ w)
  filter_upwards [hp.eventually (gt_mem_nhds hη),
    hu.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with n hn h
  apply le_trans _ hn.le
  apply measureReal_mono _ (measure_ne_top _ _)
  intro z hz
  simp only [Function.comp_apply,Real.dist_eq,Set.mem_ofPred_eq] at h hz ⊢
  linarith only [h,hz,abs_sub_le (gain Λ z 0 (arrival Λ w n)/(n*(tau Λ:ℝ)))
    (Penalty.shape Λ ((arrival Λ w n:ℝ)/(n*(tau Λ:ℝ)))) (Penalty.shape Λ w)]

theorem optimizer_deviation (c : Setup) (hu : |pace c*u| < (c.Λ:ℝ)^10)
    (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (inputs c.Λ).real {ω |
      ε*N ≤ |payment c (optimizer c u N ω) N ω - penalty c u*N|} ≤ η := by
  let w := pace c*u
  let δ := ε*c.β/tick c
  have hβ := c.positive
  have ht := tick_pos c
  have hδ : 0 < δ := by unfold δ; positivity
  have hN : Tendsto (fun N : ℕ => N*c.f.layers) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun _ => Nat.le_mul_of_pos_right _ c.layers) tendsto_id
  filter_upwards [hN.eventually (arrival_probability c.valid hu hδ hη),
    eventually_gt_atTop 0] with N hp hn
  let m := N*c.f.layers
  let x := arrival c.Λ w m
  let B := {z : Block m |
    δ ≤ |gain c.Λ z 0 x/(m*(tau c.Λ:ℝ)) - Penalty.shape c.Λ w|}
  have hm : MeasurableSet B := measurableSet_le measurable_const
    (by fun_prop)
  have he := ((world_window c.Λ 0 m).comp (Road.bits_law c.Λ)).measureReal_preimage
    hm.nullMeasurableSet
  apply le_trans _ (he.le.trans hp)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  change δ ≤ |gain c.Λ (Penalty.window ω.1 0 m) 0 x/(m*(tau c.Λ:ℝ)) - Penalty.shape c.Λ w|
  set r := gain c.Λ (Penalty.window ω.1 0 m) 0 x
  have h₁ : (m:ℝ)*(tau c.Λ:ℝ) = N*tick c := by simp [m,tick,mul_assoc]
  have h₂ : payment c (optimizer c u N ω) N ω - penalty c u*N =
      -(r/(m*(tau c.Λ:ℝ))-Penalty.shape c.Λ w)*(N*tick c/c.β) := by
    rw [optimizer,dite_eq_left hu,payment,winnerPath_travel,penalty,Penalty.deficit]
    change (v c.Λ * (tau c.Λ:ℝ) * m - r)/c.β - tick c/c.β*(v c.Λ-Penalty.shape c.Λ w)*N = _
    rw [mul_assoc,mul_comm (tau c.Λ:ℝ),h₁]
    field_simp
    ring
  have hd : δ*(N*tick c/c.β) = ε*N := by unfold δ; field_simp
  change ε*N ≤ |payment c (optimizer c u N ω) N ω - penalty c u*N| at hω
  rw [h₂,abs_mul,abs_neg,abs_of_pos (show (0:ℝ) < N*tick c/c.β by positivity),← hd] at hω
  exact le_of_mul_le_mul_right hω (by positivity)

theorem optimizer_price (c : Setup) (hu : |pace c*u| < (c.Λ:ℝ)^10)
    (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (inputs c.Λ).real {ω |
      (penalty c u+ε)*N < payment c (optimizer c u N ω) N ω} ≤ η := by
  filter_upwards [optimizer_deviation c hu hε hη] with N hN
  apply le_trans _ hN
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  apply le_trans _ (le_abs_self _)
  linarith only [hω]

end
end KPZ.Panels
