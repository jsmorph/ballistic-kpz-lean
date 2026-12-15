module

public import KPZ.Later.Potential

@[expose] public section

namespace KPZ.Later

open MeasureTheory Set Filter Penalty Road Local Junction
open scoped Classical
noncomputable section

variable {d c : Setup} {i j k t : ℤ} {ω : Inputs} {n m : ℕ}
variable {Λ : ℕ} {ε η C : ℝ} {z : Environment} {r : Route}

open scoped Topology

theorem defect_probability (h : Compatible c d C) (hε : 0 < ε) (hη : 0 < η)
    (hu : 2*C*((c.f.layers:ℝ)/d.f.layers) ≤ ε*η/2) :
    ∀ᶠ N : ℕ in atTop, (inputs c.Λ).real {ω |
      ε*N*c.β ≤ (path d).defect c.Λ 0 (N*c.f.layers) ω} ≤ η := by
  have ht := div_pos (mul_pos hε hη) (by norm_num : (0:ℝ) < 2)
  have hl := tendsto_natCast_atTop_atTop.eventually_ge_atTop (8*C/(ε*η/2))
  filter_upwards [hl,eventually_gt_atTop 0] with N hN hn
  have hh : 8*C ≤ (N:ℝ)*(ε*η/2) := (div_le_iff₀ ht).mp hN
  have hβ := c.positive
  apply le_of_mul_le_mul_left _ (show 0 < ε*N*c.β by positivity)
  apply (mul_meas_ge_le_integral_of_nonneg ((path d).defect_nonneg c.valid _ _)
    ((path d).defect_regular _ _ _).2 _).trans
  rw [← h.mesh]
  apply (partial_budget d _).trans
  rw [Nat.cast_mul]
  have ha := (div_le_iff₀ hβ).mp h.cheap
  apply (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤
    2*((N:ℝ)*c.f.layers)/d.f.layers+8)).trans
  have hb : (2*((N:ℝ)*c.f.layers)/d.f.layers+8)*C ≤ ε*N*η := by
    rw [mul_div_assoc,mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg N),hh]
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hb hβ.le).trans_eq (by ring)

theorem price (h : Compatible c d C) (hε : 0 < ε) (hη : 0 < η)
    (hu : 2*C*((c.f.layers:ℝ)/d.f.layers) ≤ (ε/2)*(η/2)/2) :
    ∀ᶠ N : ℕ in atTop, (inputs c.Λ).real {ω |
      ε*N < Panels.payment c ((path d).site ω) N ω} ≤ η := by
  filter_upwards [defect_probability h (half_pos hε) (half_pos hη) hu,
    end_probability c d (half_pos hε) (half_pos hη)] with N ha hb
  apply le_trans _ ((measureReal_union_le _ _).trans ((add_le_add ha hb).trans_eq
    (add_halves η)))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  simp only [mem_union,mem_ofPred_eq,Route.defect,Route.charge,zero_add]
  rw [mem_ofPred_eq,Panels.payment,lt_div_iff₀ c.positive] at hω
  by_cases h : ε/2*N*c.β < (path d).mark c.Λ (N*c.f.layers) ω - (path d).mark c.Λ 0 ω
  · right
    simpa only [Nat.cast_mul] using h
  left
  push_cast at *
  linarith only [hω,h]

variable {f : Filter ℕ} {A B : ℕ → Setup}

structure Periods (f : Filter ℕ) (A B : ℕ → Setup) : Prop where
  bounds : ∃ C, ∀ᶠ n in f, Compatible (A n) (B n) C
  ratio : Tendsto (fun n => ((A n).f.layers:ℝ)/(B n).f.layers) f (𝓝 0)

theorem Periods.later (h : Periods f A B) :
    Trace.Later f A (fun n => (path (B n)).site) (fun n => width (A n) (B n)) := by
  obtain ⟨C,hC⟩ := h.bounds
  refine ⟨⟨6,by norm_num,?_⟩,Eventually.of_forall fun _ => (path _).steps,?_⟩
  · filter_upwards [hC] with n hn
    exact ⟨hn.wide,tile_bound hn.wide⟩
  intro ε he η hη
  have ht := h.ratio.const_mul (2*C)
  rw [mul_zero] at ht
  filter_upwards [hC,ht.eventually (ge_mem_nhds (show 0 < ε/2*(η/2)/2 by positivity))] with n hn hh
  exact price hn he hη hh

end
end KPZ.Later
