module

public import KPZ.Calibration.PowerGrowth

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace Contact

variable {F T : ℕ → ℝ} {P : ℕ → Prop} {d L R : ℝ} {J m a b n : ℕ}

/-- A contact at i is selected when the logarithmic width drops by d within m steps. -/
def Selected (P : ℕ → Prop) (T : ℕ → ℝ) (d : ℝ) (m i : ℕ) :=
  P i ∧ T i + d ≤ T (i+m)

def BoundedGaps (P : ℕ → Prop) :=
  ∃ G : ℕ, ∀ᶠ i : ℕ in atTop, ∃ j : ℕ, i ≤ j ∧ j ≤ i+G ∧ P j

theorem step_sum (hf : ∀ i, F (i+1) ≤ F i + 1) (hab : a ≤ b) :
    F b ≤ F a + (b-a:ℕ) := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [show b+1-a=b-a+1 by omega,Nat.cast_add,Nat.cast_one]
    linarith [hf b]

private theorem local_cost (hf : ∀ i, F (i+1) ≤ F i + 1)
    (hp : ∀ i, F i < F (i+1) → P (i+1)) (ht : Monotone T)
    (hR : 0 < R) (hj : 0 < J) (hL : 2*(J:ℝ) ≤ R*L)
    (hu : ∀ i, a ≤ i → P i → T (i-J) + L ≤ T (i+J))
    (hab : a ≤ b) : F b ≤ F a + 2*J + R*(T (b+J) - T a) := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hb : b < a+2*J
    · have h₁ : ((b-a:ℕ):ℝ) ≤ 2*J := by exact_mod_cast (by omega : b-a ≤ 2*J)
      linarith [step_sum hf hab,mul_nonneg hR.le (sub_nonneg.mpr (ht (show a ≤ b+J by omega)))]
    obtain _|b := b
    · omega
    rcases le_or_gt (F (b+1)) (F b) with hl|hl
    · apply hl.trans ((ih b (by omega) (by omega)).trans _)
      gcongr
      exact ht (by omega)
    have hc := hu _ hab (hp b hl)
    have h₁ := ih (b+1-2*J) (by omega) (by omega)
    rw [show b+1-2*J+J=b+1-J by omega] at h₁
    have h₂ := step_sum hf (show b+1-2*J ≤ b+1 by omega)
    rw [show b+1-(b+1-2*J)=2*J by omega,Nat.cast_mul,Nat.cast_ofNat] at h₂
    linarith only [h₁,h₂,hL,mul_le_mul_of_nonneg_left hc hR.le]

private theorem block_cost (hf : ∀ i, F (i+1) ≤ F i + 1)
    (hp : ∀ i, F i < F (i+1) → P (i+1)) (ht : Monotone T)
    (hR : 0 < R) (hd : 0 < d) (hj : 0 < J) (hL : 2*(J:ℝ) ≤ R*L)
    (hu : ∀ i, a ≤ i → P i → T (i-J) + L ≤ T (i+J))
    (hab : a ≤ b) (hm : b ≤ a+m)
    (hn : ∀ i, a < i → i ≤ b → ¬Selected P T d (m+J) i) :
    F b ≤ F a + (1+2*J+R*d) := by
  induction hab using Nat.decreasingInduction with
  | self => linarith [Nat.cast_nonneg (α := ℝ) J,mul_pos hR hd]
  | of_succ a hab ih =>
    rcases le_or_gt (F (a+1)) (F a) with hl|hl
    · apply (ih (fun i hi => hu i (by omega)) (by omega) (fun i hi => hn i (by omega))).trans
      exact add_le_add_left hl _
    have hh := local_cost hf hp ht hR hj hL
      (fun i hi => hu i (show a ≤ i by omega)) (show a+1 ≤ b by omega)
    have h₁ : T (a+1+(m+J)) < T (a+1)+d :=
      lt_of_not_ge fun h' => hn (a+1) (by omega) (by omega) ⟨hp a hl,h'⟩
    have h₂ := (ht (show b+J ≤ a+1+(m+J) by omega)).trans h₁.le
    linarith only [hh,hf a,mul_le_mul_of_nonneg_left h₂ hR.le]


variable {Q : ℕ → Prop} {r C : ℝ}

theorem gap_cost (hr : 0 < r) (hm : 0 < m) (hc : C ≤ r*m)
    (hb : ∀ i j, a ≤ i → i ≤ j → j ≤ i+m →
      (∀ k, i < k → k ≤ j → ¬Q k) → F j ≤ F i + C)
    (hn : ∀ i, a < i → i ≤ a+n → ¬Q i) :
    F (a+n) ≤ F a + r*n + C := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n m with h|h
    · exact (hb a _ le_rfl (by omega) (by omega) hn).trans
        (add_le_add_left (le_add_of_nonneg_right (by positivity)) _)
    have hh := hb (a+(n-m)) (a+n) (by omega) (by omega) (by omega)
      (fun i hi => hn _ (by omega))
    have h₁ := ih (n-m) (by omega) (fun i hi hi' => hn i hi (by omega))
    rw [Nat.cast_sub h.le] at h₁
    linarith

theorem gaps_of_gain (hr : 0 < r)
    (h : ∀ᶠ a : ℕ in atTop, ∀ n : ℕ, (∀ i, a < i → i ≤ a+n → ¬Q i) →
      F (a+n) ≤ F a + r*n + C)
    (hi : ∃ B, ∀ᶠ i : ℕ in atTop, 2*r*i ≤ F i + B)
    (hs : ∃ B, ∀ᶠ i : ℕ in atTop, Q i → ∀ n : ℕ, n ≤ i →
      F i + 2*r*n ≤ F (i+n) + B) :
    BoundedGaps Q := by
  obtain ⟨B,hi⟩ := hi
  obtain ⟨B',hs⟩ := hs
  obtain ⟨m,hm⟩ := exists_nat_gt ((B'+C)/r)
  rw [div_lt_iff₀ hr] at hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and hs |>.and (eventually_ge_atTop m))
  have hp : ∃ i : ℕ, N ≤ i ∧ Q i := by
    by_contra! hn
    obtain ⟨M,hM⟩ := eventually_atTop.mp hi
    obtain ⟨n,h₁⟩ := exists_nat_gt ((F N+B+C)/r)
    rw [div_lt_iff₀ hr] at h₁
    have h₂ := (hN N le_rfl).1.1 (M+n) fun i hi _ => hn _ hi.le
    have h₃ := hM (N+(M+n)) (by omega)
    push_cast at h₂ h₃
    linarith only [h₁,h₂,h₃,mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) N),
      mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) M)]
  obtain ⟨a,ha,hp⟩ := hp
  refine ⟨m,?_⟩
  filter_upwards [eventually_ge_atTop a] with k hk
  induction k,hk using Nat.le_induction with
  | base => exact ⟨a,le_rfl,by omega,hp⟩
  | succ k hk ih =>
    obtain ⟨j,hj,hj',hh⟩ := ih
    rcases hj.eq_or_lt with rfl|hj
    · obtain ⟨⟨h,h'⟩,hk'⟩ := hN _ (ha.trans hk)
      by_contra! hn
      have hl := h m fun i hi hi' => hn i hi (by omega)
      linarith only [hl,h' hh m hk',hm]
    exact ⟨j,hj,by omega,hh⟩

theorem selected_gaps (hf : ∀ i, F (i+1) ≤ F i + 1)
    (hp : ∀ i, F i < F (i+1) → P (i+1)) (ht : Monotone T)
    (hd : 0 < d) (hj : 0 < J) (hL : 0 < L)
    (hu : ∀ᶠ i : ℕ in atTop, P i → T (i-J) + L ≤ T (i+J))
    (hr : 0 < r) (hi : ∃ B, ∀ᶠ i : ℕ in atTop, 2*r*i ≤ F i + B)
    (hs : ∀ m : ℕ, 0 < m → ∃ B, ∀ᶠ i : ℕ in atTop, Selected P T d m i →
      ∀ n : ℕ, n ≤ i → F i + 2*r*n ≤ F (i+n) + B) :
    ∃ m : ℕ, 0 < m ∧ BoundedGaps (Selected P T d m) := by
  let R := 2*J/L
  have hR : 0 < R := by unfold R; positivity
  have hJ : 2*J ≤ R*L := (div_mul_cancel₀ _ hL.ne').symm.le
  let C := 1+2*J+R*d
  obtain ⟨m,hm⟩ := exists_nat_gt (C/r)
  have hm' : 0 < m := by exact_mod_cast (show (0:ℝ) < C/r by unfold C; positivity).trans hm
  rw [div_lt_iff₀ hr,mul_comm] at hm
  refine ⟨m+J,by omega,gaps_of_gain (C := C) hr ?_ hi (hs _ (by omega))⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  filter_upwards [eventually_ge_atTop N] with a ha n hn
  apply gap_cost hr hm' hm.le _ hn
  intro i j hai hij hji h
  exact block_cost hf hp ht hR hd hj hJ (fun k hk => hN _ (ha.trans (hai.trans hk))) hij hji h

end Contact

end
end KPZ.Fields
