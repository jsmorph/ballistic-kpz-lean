module

public import KPZ.Records.Link

@[expose] public section

namespace KPZ.Records

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

def fee (C m : ℝ) (k j : ℕ) : ℝ := (C+2*|m|)*(j:ℝ)^2*width k j

def budget (C m : ℝ) (k j : ℕ) : ℝ :=
  16*(C+2*|m|)*(2*(j:ℝ)^2+4*j+6)*width k j

variable {c b C m r : ℝ} {k L i j J a : ℕ} {rs : List History}

theorem fee_nonneg (hC : 0 ≤ C) (m : ℝ) (k j : ℕ) : 0 ≤ fee C m k j := by
  unfold fee
  positivity

theorem budget_nonneg (hC : 0 ≤ C) (m : ℝ) (k j : ℕ) : 0 ≤ budget C m k j := by
  unfold budget
  positivity

theorem cover_fee (C m : ℝ) (k : ℕ) (hj : 1 ≤ j) :
    C*(j:ℝ)^2*width k j + 2*|m| ≤ fee C m k j := by
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hw : (1:ℝ) ≤ width k j := by exact_mod_cast (show 1 ≤ width k j from width_pos _ _)
  have hq : 1 ≤ (j:ℝ)^2 * width k j := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hj') hw
  unfold fee
  linarith [mul_le_mul_of_nonneg_left hq (abs_nonneg m)]

theorem budget_step (C m : ℝ) (hj : j < k) :
    budget C m k j = 16*fee C m k j + budget C m k (j+1) := by
  have hw : width k j = 2*width k (j+1) := by
    rw [width,width,show k-j = k-(j+1)+1 by omega,pow_succ']
  unfold budget fee
  rw [hw]
  push_cast
  ring

theorem budget_mono (hC : 0 ≤ C) (m : ℝ) (hi : i ≤ j) (hj : j ≤ k) :
    budget C m k j ≤ budget C m k i := by
  induction j, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have he := budget_step C m (show j < k by omega)
    linarith [fee_nonneg hC m k j,ih (by omega)]

theorem budget_small (hC : 0 ≤ C) (m : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ k, J ≤ k → budget C m k J ≤ δ*2^k := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 2
    (by norm_num : (1:ℝ) < 2)).const_mul (192*(C+2*|m|))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const hδ,eventually_ge_atTop 1] with J h hJ k hk
  have hj : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  have he : 2*(J:ℝ)^2+4*J+6 ≤ 12*(J:ℝ)^2 := by nlinarith
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  have hw : (2:ℝ)^J * width k J = 2^k := by
    rw [width,Nat.cast_pow,Nat.cast_ofNat,← pow_add,Nat.add_sub_of_le hk]
  calc
    _ ≤ 16*(C+2*|m|)*(12*(J:ℝ)^2)*width k J := by unfold budget; gcongr
    _ = 192*(C+2*|m|)*(J:ℝ)^2*width k J := by ring
    _ ≤ δ*2^J*width k J := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
    _ = _ := by rw [mul_assoc,hw]

theorem MeshGood.link (hg : MeshGood c b C k L J rs)
    (hC : 0 ≤ C) (hJ : 1 ≤ J) (hcost : budget C m k J ≤ 2^k)
    (hj : J ≤ j) (hl : j ≤ last k L) (hk : j ≤ k)
    (hr : |r| ≤ 8*2^k) (ha : mesh L j ∣ a) (ht : a+mesh L j ≤ rs.length) :
    Link rs c b (9*2^k) m a (a+mesh L j) (marker c b r a) (marker c b r (a+mesh L j))
      (fee C m k j) := by
  have hf := cover_fee C m k (hJ.trans hj)
  have h₁ : fee C m k j ≤ budget C m k j := by
    unfold fee budget
    have hq : (j:ℝ)^2 ≤ 16*(2*(j:ℝ)^2+4*j+6) := by nlinarith
    have h0 : 0 ≤ C+2*|m| := by positivity
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq h0)
      (Nat.cast_nonneg (width k j) : (0:ℝ) ≤ _)]
  have hR : C*(j:ℝ)^2*width k j ≤ (2:ℝ)^k :=
    le_trans (by linarith [abs_nonneg m] : C*(j:ℝ)^2*width k j ≤ fee C m k j)
      (h₁.trans ((budget_mono hC m hj hk).trans hcost))
  exact ((hg j hj hl a ha ht).link hr hR ht).weaken hf


theorem MeshGood.chain (hg : MeshGood c b C k L J rs)
    (hC : 0 ≤ C) (hJ : 1 ≤ J) (hcost : budget C m k J ≤ 2^k)
    (hj : J ≤ j) (hl : j ≤ last k L) (hk : j ≤ k)
    (hr : |r| ≤ 8*2^k) {d : ℕ} (ha : mesh L j ∣ a) (hd : mesh L j ∣ d)
    (had : a ≤ d) (ht : d ≤ rs.length) (hlen : d ≤ a + 16*mesh L j) :
    Link rs c b (9*2^k) m a d (marker c b r a) (marker c b r d) (16*fee C m k j) := by
  have steps (n : ℕ) (hn : a+n*mesh L j ≤ rs.length) :
      Link rs c b (9*2^k) m a (a+n*mesh L j) (marker c b r a)
        (marker c b r (a+n*mesh L j)) (n*fee C m k j) := by
    induction n with
    | zero =>
      simp only [zero_mul,add_zero,Nat.cast_zero] at hn ⊢
      have hm := marker_band_wide c b a (one_le_pow₀ (by norm_num)) hr
      exact Link.wait le_rfl hn hm hm (by simp)
    | succ n ih =>
      rw [Nat.succ_mul,← add_assoc] at hn ⊢
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (ih (by omega)).append (hg.link hC hJ hcost hj hl hk hr
        (dvd_add ha (dvd_mul_left _ _)) hn)
  obtain ⟨n,hn⟩ := Nat.dvd_sub hd ha
  rw [Nat.mul_comm] at hn
  have he : d = a+n*mesh L j := by omega
  subst d
  have hn' : (n:ℝ) ≤ 16 := by
    exact_mod_cast (Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hlen) (mesh_pos L j))
  exact (steps n ht).weaken (mul_le_mul_of_nonneg_right hn' (fee_nonneg hC m k j))

end
end KPZ.Records
