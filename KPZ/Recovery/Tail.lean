module

public import KPZ.Narrow.Lists
public import KPZ.Panels.LongPrice

@[expose] public section

namespace KPZ.Recovery

open MeasureTheory Set Filter Topology Penalty Road Local Junction Hull Panels
open scoped Classical
noncomputable section

variable {U : Ultrafilter ℕ} {C : ℕ → Setup} {J P T : ℕ}
  {κ K D h L ε η u : ℝ} {c : Setup} {ω : Inputs}

open KPZ.Lattice Narrow

theorem list_tail (hs : Spacing J P) (ht : 0 < T)
    (h₀ : (0,0) ∈ attainable (U:Filter ℕ) C P)
    (r : ℕ) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ A : ℝ in atTop, ∀ᶠ n in (U:Filter ℕ), ∀ᶠ N : ℕ in atTop,
      (inputs (C n).Λ).real {ω | ε*N < largest (C n) P T A 0 (r*N) 1 ω} ≤ η := by
  let δ := ε*η/(r+1:ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_gt_atTop 0,all_lists hs ht h₀ hd] with A hA ha
  filter_upwards [ha] with n hn
  filter_upwards [eventually_gt_atTop 0] with N hN
  obtain ⟨hi,he⟩ := hn 0 (r*N) 1
  have hp := largest_nonneg (C n) P T hA.le 0 (r*N) 1
  have hx := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hp) hi (ε*N)
  refine le_trans (b := (inputs (C n).Λ).real {ω | ε*N ≤ largest (C n) P T A 0 (r*N) 1 ω})
    (measureReal_mono ?_ (measure_ne_top _ _)) ?_
  · intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    exact hω.le
  apply (mul_le_mul_iff_right₀ (show 0 < ε*N by positivity)).mp
  apply hx.trans (he.trans ?_)
  rw [Nat.cast_one,one_mul,Nat.cast_mul]
  calc
    _ ≤ δ*((r:ℝ)*N+N) := by gcongr; exact_mod_cast hN
    _ = _ := by unfold δ; field_simp

theorem trace_tail (hs : Spacing J P) (ht : 0 < T) (hκ : 0 < κ)
    (hK : Supports (U:Filter ℕ) C P κ K) (h₀ : (0,0) ∈ attainable (U:Filter ℕ) C P)
    (X : ℕ → ℕ → Inputs → ℤ → ℤ) {B : ℕ → ℕ}
    (he : ∀ η > (0:ℝ), ∀ᶠ n in (U:Filter ℕ), ∀ᶠ N : ℕ in atTop,
      (inputs (C n).Λ).real {ω | ¬ Eligible (C n) (B n) L N ω (X n N ω)} ≤ η)
    (d : ℕ) :
    Trace.SmallTail (U:Filter ℕ) (fun n => inputs (C n).Λ)
      (fun n => (C n).saving P T)
      (fun n N ω => trace (C n) (X n N ω) N d) := by
  intro ε hε η hη
  obtain ⟨r,_,hr⟩ := regulation hs hκ hK B L
  have hp : 0 < η/3 := by positivity
  filter_upwards [list_tail hs ht h₀ (tourFactor d*r) hε hp,eventually_gt_atTop 0] with A hA ha
  filter_upwards [hr,he _ hp,hA] with n hn hn' hn''
  filter_upwards [hn.measure hp,hn',hn'',eventually_ge_atTop (B n),
    eventually_gt_atTop 0] with N hN hN' hN'' hb hN₀
  have hu := (measureReal_union_le _ _).trans
    (add_le_add hN ((measureReal_union_le _ _).trans (add_le_add hN' hN'')))
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hu.trans_eq (by ring))
  intro ω hω
  by_contra hx
  simp only [mem_union,mem_ofPred_eq,not_or,not_not,not_lt] at hx
  obtain ⟨hreg,hel,hmax⟩ := hx
  have htour := path_tour (hel.2.1.trans hb) hN₀ d
  have hv := htour.mono (show tourFactor d * variation (C n) (X n N ω) N ≤
      tourFactor d * r * N by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (hreg _ hel).1)
  exact (not_lt.mpr ((trace_valid hv).le_bestList
    (f := fun y => high A ((C n).saving P T y ω)) (fun _ => high_nonneg ha.le _) |>.trans hmax)) hω

end
end KPZ.Recovery
