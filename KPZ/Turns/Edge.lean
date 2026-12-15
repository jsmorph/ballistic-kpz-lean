module

public import KPZ.Turns.Split

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

theorem angle_cost (α : ℝ) {i n : ℕ} (hn : n ≤ T*duration i) :
    1/amplitude α i*n*(speed-profile (angle α i)) ≤ T := by
  have hi := amplitude_pos α i
  have ht : (n:ℝ) ≤ T*2^i := by
    simpa using Nat.cast_le (α := ℝ) |>.mpr hn
  apply le_trans (mul_le_mul_of_nonneg_left (loss_width_le (price_pos α i).le)
    (show 0 ≤ 1/amplitude α i*n by positivity))
  change 1/amplitude α i*n*(amplitude α i/2^i) ≤ T
  field_simp
  rwa [mul_comm]

theorem edge_crossing (A : Setup α) (hT : 0 < T) {d : ℤ} (hd : 0 < d) :
    ∃ R p : ℝ, 0 < R ∧ 0 < p ∧ ∀ᶠ i : ℕ in atTop,
      ∀ (n : ℕ) (w : ℤ), 0 < n → n ≤ T*duration i → 0 < w → (w:ℝ) ≤ Dyad.radius α i →
        ((d:ℝ)+3)*w ≤ n*angle α i → ∃ (D : Box) (x y : ℤ), |y-x|=d*w ∧
          p ≤ (law D n).real (crossing {x} {y} (R*amplitude α i)) := by
  obtain ⟨C,hC,h⟩ := A.free_bound hT zero_lt_one
  obtain ⟨M,_,h'⟩ := A.free_bound hT (by norm_num : (0:ℝ)<2)
  let θ := 3+2*C+(d:ℝ)+mass 1+T
  have hC' : 0 < C := by linarith
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hθ : 0 < θ := by
    have hm := mass_nonneg 1
    unfold θ
    positivity
  let b := 1+(θ+1)*(d:ℝ)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b+2,testMass (-b) M,by positivity,testMass_pos _ _,?_⟩
  filter_upwards [h,h',(amplitude_large A.alpha).eventually_ge_atTop speed]
    with i h h' hi n w hn hn' hw hw' hv
  have ha := amplitude_pos α i
  have hL : LocalBound n w (1/amplitude α i) C := fun D j k =>
    h n hn' D _ _ (Or.inl (short_cell hw' _))
  have hz : 1/amplitude α i*speed ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ha,one_mul,one_mul]
    exact hi
  have hv' : |angle α i| ≤ 1 := by
    rw [abs_of_pos (angle_pos _ _)]
    exact (width_mem (price_pos _ _).le).2
  obtain ⟨D,x,y,hxy,hm⟩ := sharp_crossing hL hC'.le hw hn (by positivity) hz hd hθ.le hv' hv
    (by unfold θ; linarith only [angle_cost α hn'])
  refine ⟨D,x,y,?_,?_⟩
  · have he := mul_pos hd hw
    rw [abs_eq_max_neg]
    omega
  have he : -(1/amplitude α i*((b+2)*amplitude α i)) ≤ -b-2 := by
    rw [mul_left_comm,div_mul_cancel₀ _ ha.ne']
    linarith
  apply large_free (by positivity) he hm
  rw [← mul_div_assoc,mul_one]
  exact h' n hn' D _ _ (Or.inl (short_singleton (Dyad.radius_pos _ _).le _))

theorem edge (A : Setup α) (hT : 0 < T) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i : ℕ in atTop, ∀ n : ℕ, δ*2^i ≤ (n:ℝ) → n ≤ T*duration i →
      ∃ y : ℤ, 0 ≤ y ∧ n*angle α i-η*Dyad.radius α i ≤ y ∧
        (y:ℝ) ≤ n*angle α i ∧ B n y ≤ K*amplitude α i := by
  obtain ⟨ν,d,hν,hd,hs⟩ := split A T hδ hη
  obtain ⟨R,p,hR,hp,he⟩ := edge_crossing A hT hd
  obtain ⟨L,hL,hl⟩ := vertical A T hν
  obtain ⟨K,hK,hb⟩ := mean_of_offer A hT hδ (by positivity : 0 < p/4)
    (by positivity : 0 < R+2*L)
  refine ⟨K,hK,?_⟩
  filter_upwards [hs,he,hl,hb] with i hs he hl hb n hn hn'
  obtain ⟨h,m,w,hh,hm,hm',hw,hw',h₁,h₂,h₃⟩ := hs n hn hn'
  obtain ⟨D,x,y,hxy,hc⟩ := he m w hm' (by omega) hw hw' h₁
  have ha : (law D m).real (crossing {x} {y} (R*amplitude α i)) ≤
      4*(clocks n).real (offer n x y ((R+2*L)*amplitude α i)) := by
    apply attach_window (s := L*amplitude α i) (h := h) (by omega) D _ _ (by linarith)
    · exact fun j hj hj' => hl _ (hh.trans (Nat.cast_le.mpr hj)) (by omega) _
    exact fun j hj hj' => hl _ (hh.trans (Nat.cast_le.mpr (by omega))) (by omega) _
  rw [offer_prob,hxy] at ha
  refine ⟨d*w,(mul_pos hd hw).le,by rw [Int.cast_mul]; exact h₂,by rw [Int.cast_mul]; exact h₃,?_⟩
  exact hb n hn hn' _ ((div_le_iff₀' (by norm_num)).mpr (hc.trans ha))

end
end KPZ.Turns
