module

public import KPZ.RoadUpper.Padding

@[expose] public section

namespace KPZ.RoadUpper

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad Barrier
open scoped Witness

variable {α r s t p q : ℝ} {i j n h H R : ℕ} {x y z : ℤ} {ω : Sample n} {D : Box}

variable {σ v b W C : ℝ} {d : ℤ}

theorem control (A : Setup α) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i : ℕ in atTop, ∀ j : ℕ, ∀ b : ℝ,
      2*(C+j)*amplitude α i ≤ b →
      ∀ m : ℕ, m ≤ duration i → Controlled m (1/b) (2^j*Dyad.radius α i) := by
  obtain ⟨M,hM,h⟩ := A.free_bound Nat.one_pos zero_lt_one
  refine ⟨M+1,by linarith,?_⟩
  filter_upwards [h] with i hi
  intro j b hb m hm D S U hS
  have ha := amplitude_pos α i
  have hM' := zero_le_one.trans hM
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
  have ht := wide (fun S h => hi m (by simpa) D S U (Or.inl h)) hS
  have hh : 2*(1/b)*(M+j+1) ≤ 1/amplitude α i := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ hb' ha]
    linarith only [hb]
  refine ⟨diluted (by positivity) (by positivity) ?_ ht,
    diluted (by positivity) (by positivity) hh ht⟩
  linarith only [hh,show 0 ≤ 1/amplitude α i by positivity]

theorem chance (A : Setup α) (hσ : 0 < σ) (hσ' : σ < 1)
    (hd : 0 < d) (hσd : 12 ≤ σ*d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i : ℕ in atTop, ∀ j n : ℕ, duration i ≤ 2*n → n ≤ duration i →
      ∀ b : ℝ, 2*(C+j)*amplitude α i ≤ b → ∀ v : ℝ, 0 < v → v ≤ 1 →
      8*(d+3:ℝ) ≤ σ*(n*v) → n*v ≤ 2^j*Dyad.radius α i → n*loss v ≤ 2*b →
      ∀ x : ℤ, |(x:ℝ)| ≤ (1-σ)*(n*v) →
      testMass (-expense d) 2/4 ≤ (clocks n).real (offer n 0 x ((expense d+4)*b)) := by
  obtain ⟨C,hC,h⟩ := control A
  have hD := A.hD
  refine ⟨C+A.D,by linarith,?_⟩
  filter_upwards [h,A.cost (show 0 < σ/32 by positivity),
    (amplitude_large A.alpha).eventually (eventually_ge_atTop speed)] with i hi he hs
  intro j n hn hn' b hb v hv hv' hl hw hq x hx
  have ha := amplitude_pos α i
  have hj : 0 ≤ (j:ℝ) := by positivity
  have hb₀ : speed ≤ b := by
    apply hs.trans
    apply le_trans _ hb
    exact le_mul_of_one_le_left ha.le (by linarith)
  have hc : 2*(C+j)*amplitude α i ≤ b :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith : 2*(C+(j:ℝ)) ≤ 2*(C+A.D+j)) ha.le) hb
  have hd' : 2*A.D*amplitude α i ≤ b :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith : 2*A.D ≤ 2*(C+A.D+j)) ha.le) hb
  obtain ⟨h,m,w,hh,hH,hm,hp,hx',ht,hW⟩ := pad hσ hσ' hd hσd hv hv' hn hl
  have hmv : (m:ℝ)*loss v ≤ 2*b :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show m ≤ n by omega))
      (loss_nonneg (by rwa [abs_of_pos hv]))).trans hq
  obtain ⟨D,y,z,hy,hp'⟩ := small_cross (hi j b hc m (by omega)) hp (hW.trans hw) hm hd
    hb₀ hv hv' ht hmv (hx.trans hx')
  have hvrt (x : ℤ) (s : ℕ) (hs : h ≤ s) (hs' : s ≤ n) :
      1/2 ≤ (clocks s).real (offer s x x (2*A.D*amplitude α i)) := by
    rw [cast_duration] at hH
    apply he s (hH.trans (Nat.cast_le.mpr hs)) (hs'.trans hn') x x
    rw [sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg A.rho.le (by positivity)) (angle_pos _ _).le
  have ht := attach_window (h := h) (H := n) (n := m) (by omega) D
    (fun u hu hu' => hvrt y u hu (by omega)) (fun u hu hu' => hvrt z u (by omega) (by omega))
    (r := (expense d+2)*b) (w := (expense d+4)*b) (by linarith only [hd'])
  rw [offer_prob n y z,hy] at ht
  rw [offer_prob n 0 x,sub_zero,div_le_iff₀ (by norm_num : (0:ℝ) < 4),mul_comm]
  exact hp'.trans ht

end
end KPZ.RoadUpper
