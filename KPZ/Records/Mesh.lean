module

public import KPZ.Records.Minimum

@[expose] public section

namespace KPZ.Records

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

def width (k j : ℕ) := 2^(k-j)
def mesh (L j : ℕ) := 2^(Nat.log 2 L - (4*j+1))
def cutoff (k : ℕ) := (k+7)/8
def last (k L : ℕ) := (Nat.log 2 L - cutoff k - 1)/4

structure Ready (b K p : ℝ) (k₀ k L : ℕ) : Prop where
  cubic : L ≤ (2^k)^3
  subcritical : ∀ {j n : ℕ}, j ≤ k-k₀ → 1 ≤ n → 16^j*n < L →
    p < crossingChance b K (2^(k-j)) n
  base : 4*k₀ ≤ k
  large : 2 ≤ k
  linear : 2^k ≤ L

variable {b K p : ℝ} {k₀ k L j i : ℕ}

theorem width_pos (k j : ℕ) : 0 < width k j := Nat.pow_pos (by decide)
theorem mesh_pos (L j : ℕ) : 0 < mesh L j := Nat.pow_pos (by decide)

theorem mesh_dvd (L : ℕ) (h : i ≤ j) : mesh L j ∣ mesh L i :=
  Nat.pow_dvd_pow _ (by omega)

theorem mesh_antitone (L : ℕ) : Antitone (mesh L) :=
  fun _ _ h => Nat.le_of_dvd (mesh_pos _ _) (mesh_dvd L h)

theorem Ready.positive (h : Ready b K p k₀ k L) : 1 ≤ L :=
  (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans h.linear

theorem Ready.log_lower (h : Ready b K p k₀ k L) : k ≤ Nat.log 2 L :=
  Nat.le_log_of_pow_le (by decide) h.linear

theorem Ready.log_upper (h : Ready b K p k₀ k L) : Nat.log 2 L ≤ 3*k := by
  have he := Nat.log_mono_right (b := 2) h.cubic
  rw [← pow_mul, Nat.log_pow (by decide), Nat.mul_comm] at he
  exact he

theorem Ready.active (h : Ready b K p k₀ k L) (hj : j ≤ last k L) :
    cutoff k + 4*j+1 ≤ Nat.log 2 L := by
  have := h.log_lower
  have := h.large
  unfold last cutoff at *
  omega

theorem Ready.level_bound (h : Ready b K p k₀ k L) (hj : j ≤ last k L) : 4*j ≤ 3*k := by
  have := h.active hj
  have := h.log_upper
  omega

theorem Ready.width_scale (h : Ready b K p k₀ k L) (hj : j ≤ last k L) :
    2^j * width k j = 2^k := by
  have := h.level_bound hj
  rw [width,← pow_add,Nat.add_sub_of_le (by omega)]

theorem Ready.width_lower (h : Ready b K p k₀ k L) (hj : j ≤ last k L) :
    2^(k/4) ≤ width k j := by
  have := h.level_bound hj
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Ready.mesh_cutoff (h : Ready b K p k₀ k L) (hj : j ≤ last k L) :
    2^cutoff k ≤ mesh L j := by
  have := h.active hj
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Ready.mesh_last (h : Ready b K p k₀ k L) :
    mesh L (last k L) < 16 * 2^cutoff k := by
  have := h.log_lower
  have := h.large
  rw [mesh, show (16 : ℕ) = 2^4 by decide, ← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  unfold last cutoff at *
  omega

theorem Ready.mesh_step (h : Ready b K p k₀ k L) (hj : j < last k L) :
    mesh L j = 16 * mesh L (j+1) := by
  have := h.active (Nat.succ_le_iff.mpr hj)
  rw [mesh,mesh,show (16 : ℕ) = 2^4 by decide,← pow_add]
  congr 1
  omega

theorem Ready.mesh_upper (h : Ready b K p k₀ k L) (hj : j ≤ last k L) :
    16^j * mesh L j < L := by
  have := h.active hj
  rw [mesh,show (16 : ℕ) = 2^4 by decide,← pow_mul,← pow_add]
  exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega))
    (Nat.pow_log_le_self 2 (Nat.ne_of_gt h.positive))

theorem Ready.mesh_lower (h : Ready b K p k₀ k L) (hj : j ≤ last k L) :
    L < 4*16^j * mesh L j := by
  have := h.active hj
  rw [mesh,show (16 : ℕ) = 2^4 by decide,show (4 : ℕ) * (2^4)^j =
    2^(2+4*j) by rw [pow_add,pow_mul]; rfl,← pow_add]
  rw [show 2+4*j + (Nat.log 2 L - (4*j+1)) = (Nat.log 2 L).succ by omega]
  exact Nat.lt_pow_succ_log_self (by decide) L

theorem Ready.crossing (h : Ready b K p k₀ k L) (hj : j ≤ last k L)
    {n : ℕ} (hn : 1 ≤ n) (hl : n ≤ mesh L j) :
    p < crossingChance b K (width k j) n := by
  have := h.level_bound hj
  have := h.base
  exact h.subcritical (j := j) (by omega) hn
    ((Nat.mul_le_mul_left _ hl).trans_lt (h.mesh_upper hj))

theorem eventually_ready (hb : |b| < 1) (hK : 100 ≤ K) (hp : p < 1) (k₀ : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L, Record b K p k₀ k L → Ready b K p k₀ k L := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℕ) < 2 by decide)
  filter_upwards [eventually_ge_atTop (4*k₀),eventually_ge_atTop 2,
    ht.eventually (above_linear hb hK hp 1)] with k hk hl hs L hL
  have he := hs L hL.first
  rw [one_mul] at he
  exact ⟨hL.cubic,hL.subcritical,hk,hl,Nat.cast_le.mp he.le⟩

theorem eventually_last (J : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L, 2^k ≤ L → J ≤ last k L := by
  filter_upwards [eventually_ge_atTop (8*J+8)] with k hk L hL
  have := Nat.le_log_of_pow_le (by decide) hL
  unfold last cutoff
  omega

theorem ready_records (hb : |b| < 1) (hK : 100 ≤ K) (hp : 0 < p) (hp' : p < 1)
    (hf : FastStrip b (slopePlus b)) :
    ∃ k₀, ∃ᶠ k : ℕ in atTop, ∃ L, FirstRare b K p (2^k) L ∧ Ready b K p k₀ k L := by
  obtain ⟨k₀,h⟩ := exists_records hb hK hp hf
  refine ⟨k₀,(h.and_eventually (eventually_ready hb hK hp' k₀)).mono ?_⟩
  rintro k ⟨⟨L,hL⟩,hr⟩
  exact ⟨L,hL.first,hr L hL⟩

theorem cutoff_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, 16*(2:ℝ)^cutoff k ≤ δ*2^k := by
  have ht : Tendsto (fun k => k-cutoff k) atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [eventually_ge_atTop (2*n+2)] with k hk
    unfold cutoff
    omega
  have hg := ((tendsto_pow_atTop_atTop_of_one_lt
    (show (1 : ℝ) < 2 by norm_num)).comp ht).const_mul_atTop hδ
  filter_upwards [hg.eventually (eventually_ge_atTop 16)] with k hk
  have he : k-cutoff k + cutoff k = k := Nat.sub_add_cancel (by unfold cutoff; omega)
  calc
    _ ≤ δ * 2^(k-cutoff k) * 2^cutoff k :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by rw [mul_assoc,← pow_add,he]

end
end KPZ.Records
