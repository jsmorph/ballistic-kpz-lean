module

public import KPZ.RoadUpper.Flight

@[expose] public section

namespace KPZ.RoadUpper

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad Barrier
open scoped Witness

variable {α r s t p q : ℝ} {i j n h H R : ℕ} {x y z : ℤ} {ω : Sample n} {D : Box}

theorem confined_likely (A : Setup α) (hp : 0 < p) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ K : ℝ, 0 < K → ∃ L : ℝ, 0 < L ∧
      ∀ᶠ i : ℕ in atTop, ∀ n R : ℕ, n ≤ duration i → L*Dyad.radius α i ≤ R →
      ∀ z : ℤ, z.natAbs ≤ R → ∀ r : ℝ, B*amplitude α i ≤ r → r ≤ K*amplitude α i →
      p ≤ (clocks n).real (offer n 0 z r) →
      (grid 1 n).real {ω | ¬Crossing (window 0 R) ω {0} {z} (3*r)} ≤ 1-p/2 := by
  obtain ⟨S,hS,hs⟩ := A.high_savings Nat.one_pos (by positivity : 0 < p/8)
  refine ⟨max 1 S,le_max_left _ _,?_⟩
  intro K hK
  obtain ⟨L,hL,hl⟩ := long_flight A (by positivity : 0 < p/8)
    (by positivity : 0 < K+S+1)
  refine ⟨L,hL,?_⟩
  filter_upwards [hs,hl,(amplitude_large A.alpha).eventually_ge_atTop speed] with
    i hs hl hi n R hn hR z hz r hr hr' ho
  have ha := amplitude_pos α i
  have hW := Dyad.radius_pos α i
  let s := S*amplitude α i
  have hs' : s ≤ r := (mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le).trans hr
  have h₁ : (grid 1 n).real (flight n {0} Set.univ (-s)) ≤ p/8 :=
    hs n (by simpa) _ _ (Or.inl (short_singleton hW.le _))
  have h₂ : (grid 1 n).real (flight n Set.univ {z} (-s)) ≤ p/8 :=
    hs n (by simpa) _ _ (Or.inr (short_singleton hW.le _))
  have ht : r+s+speed ≤ (K+S+1)*amplitude α i := by
    unfold s
    linarith only [hr',hi]
  have he (y : ℤ) (hy : |(y:ℝ)|=(R:ℝ)) :
      (grid 1 n).real (flight n {0} {y} (r+s+speed)) ≤ p/8 :=
    (measureReal_mono (link_mono Set.Subset.rfl Set.Subset.rfl ht) (measure_ne_top _ _)).trans
      (hl n hn y (by rwa [hy]))
  have h₃ := he (-(R:ℤ)) (by simp)
  have h₄ := he (R:ℤ) (by simp)
  change (grid 1 n).real {ω | Crossing (window 0 R) ω {0} {z} (3*r)}ᶜ ≤ _
  rw [probReal_compl_eq_one_sub (crossing_measurable _ _ _ _),sub_le_sub_iff_left]
  have hv : p/2 ≤ (grid 1 n).real {ω | Crossing (window 0 R) ω {0} {z} (r+2*s)} := by
    linarith only [ho,confined_prob hz n r s,h₁,h₂,h₃,h₄]
  exact hv.trans (measureReal_mono
    (fun _ h => Crossing.mono h (by linarith)) (measure_ne_top _ _))

theorem radius_amplitude (A : Setup α) :
    ∀ᶠ i : ℕ in atTop, amplitude α i ≤ speed*Dyad.radius α i := by
  filter_upwards [(price_limit A.half).eventually (gt_mem_nhds speed_pos)] with i hi
  have hp : price α i/speed ≤ 1 := (div_le_iff₀ speed_pos).mpr (by simpa using hi.le)
  have he := abs_of_nonneg (div_nonneg (price_pos α i).le speed_pos.le)
  have hv : price α i/speed ≤ angle α i := by
    apply le_width ⟨div_nonneg (price_pos _ _).le speed_pos.le,hp⟩
    apply (loss_linear (he.le.trans hp)).trans
    rw [he,mul_div_cancel₀ _ speed_pos.ne']
  rw [price,div_le_iff₀' speed_pos,div_le_iff₀ (by positivity)] at hv
  unfold Dyad.radius
  linarith only [hv]


theorem strip_mean (hl : 0 < loss (1/4)) (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, Setup α →
      ∃ B : ℝ, 1 ≤ B ∧ ∀ K : ℝ, 0 < K → ∃ L : ℝ, 0 < L ∧
      ∀ᶠ i : ℕ in atTop, ∀ n R : ℕ, duration i ≤ 2*n → n ≤ duration i →
      L*Dyad.radius α i ≤ R → R ≤ n^2 → ∀ z : ℤ, z.natAbs ≤ R →
      ∀ r : ℝ, B*amplitude α i ≤ r → r ≤ K*amplitude α i →
      p ≤ (clocks n).real (offer n 0 z r) →
      (∫ ω, stripCost (window 0 R) {0} {z} ω ∂grid 1 n) ≤ C*r := by
  obtain ⟨C,hC,h⟩ := signed_barrier_strip hl (p := 1) le_rfl ENNReal.one_ne_top
    (show 0 ≤ 1-p/2 by linarith) (by linarith)
  refine ⟨C*3,by positivity,?_⟩
  intro α A
  obtain ⟨B,hB,hb⟩ := confined_likely A hp
  refine ⟨B,hB,?_⟩
  intro K hK
  obtain ⟨L,hL,hl⟩ := hb K hK
  have hv := speed_pos
  refine ⟨L+3*K*speed,by positivity,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h _ A.alpha)
  have ht : Tendsto duration atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)
  filter_upwards [hl,radius_amplitude A,ht.eventually_ge_atTop (2*N+8)] with
    i hl ha hi n R hn hn' hR hR' z hz r hr hr' ho
  have hw := Dyad.radius_pos α i
  have hL' : L*Dyad.radius α i ≤ R := (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) hw.le).trans hR
  have hf := hl n R hn' hL' z hz r hr hr' ho
  have h₁ : (n:ℝ)^α ≤ 3*r := by
    have he := (power_le_amplitude A.alpha hn').trans
      ((le_mul_of_one_le_left (amplitude_pos _ _).le hB).trans hr)
    linarith only [he,Real.rpow_nonneg (Nat.cast_nonneg n) α]
  have h₂ : ((-(R:ℤ)):ℝ)+3*r ≤ (R:ℤ) := by
    push_cast
    linarith only [hR,mul_le_mul_of_nonneg_left ha hK.le,hr',mul_pos hL hw,Nat.cast_nonneg (α := ℝ) R]
  have h₃ : (window 0 R).card ≤ n^4 := by
    rw [window_card,show n^4=(n^2)^2 by ring]
    have hn₀ : 4 ≤ n^2 := by nlinarith [show 4 ≤ n by omega]
    nlinarith
  have hg := hN n (by omega) _ h₁ (window 0 R) {0} {z} (-(R:ℤ)) R (by simp [window]) (by simpa using h₂)
    h₃ (Finset.singleton_nonempty _) (by simp) (by simpa using hf)
  rw [Finset.coe_singleton] at hg
  rw [mul_assoc]
  exact (le_abs_self _).trans (hg.mean le_rfl)

end
end KPZ.RoadUpper
