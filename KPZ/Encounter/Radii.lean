module

public import KPZ.Response.HorizonTheorem
public import KPZ.Response.AnnulusFeasible

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Geometry
open Response.Coordinates.Shell

variable {n N : ℝ≥0} {ρ G : ℝ} {D M : ℕ}

private theorem powers {x : ℝ} (hn : 0 < (n:ℝ)) (j : ℕ) :
    (n^x ≤ dyad j ↔ x*log n ≤ j*log 2) ∧ (dyad j ≤ n^x ↔ j*log 2 ≤ x*log n) := by
  have hd := NNReal.coe_pos.mpr (dyad_pos j)
  have hx : 0 < ((n^x:ℝ≥0):ℝ) := by rw [NNReal.coe_rpow]; positivity
  constructor <;> rw [← NNReal.coe_le_coe,← log_le_log_iff (by assumption) (by assumption),
    NNReal.coe_rpow,log_rpow hn,dyad_real,log_pow]

private theorem select_level {L : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hL : 1 ≤ L) (ht : 16 ≤ ρ*L) (ℓ₀ : ℕ) (hℓ : 2*ℓ₀ ≤ L) :
    ∃ D M : ℕ, 8*L ≤ D ∧ (D:ℝ) ≤ 20*L ∧
      ρ/8*L ≤ M ∧ ∃ l : Fin M → ℕ, (∀ i j, l i+i.val = l j+j.val) ∧
        ∀ i, ℓ₀ ≤ l i ∧ l i+1 < D ∧
          (1-ρ/2)*L ≤ l i * log 2 ∧ (l i:ℝ) * log 2 ≤ (1-ρ/4)*L := by
  have hl := zero_lt_one.trans_le hL
  have hl₂ : 1/2 ≤ log 2 := by linarith only [log_two_gt_d9]
  have hl₂' : log 2 ≤ 1 := by linarith only [log_two_lt_d9]
  have hp : 0 < log 2 := by linarith only [hl₂]
  let D := ⌈8*L⌉₊
  let M := ⌈ρ/8*L⌉₊
  let j := ⌈(1-ρ/2)*L/log 2⌉₊
  let l : Fin M → ℕ := fun i => j+(M-(i.val+1))
  have h₁ : 8*L ≤ D := Nat.le_ceil _
  have h₂ : (D:ℝ) < 8*L+1 := Nat.ceil_lt_add_one (by positivity)
  have h₃ : (M:ℝ) < ρ/8*L+1 := Nat.ceil_lt_add_one (by positivity)
  have h₄ : (1-ρ/2)*L ≤ j*log 2 := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h₅ : (j:ℝ)*log 2 < (1-ρ/2)*L+log 2 := by
    have h : 0 < 1-ρ/2 := by linarith only [hρ']
    have hh : (j:ℝ) < (1-ρ/2)*L/log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [(lt_div_iff₀ hp).mp (show (j:ℝ)-1 < (1-ρ/2)*L/log 2 by linarith only [hh])]
  have h₆ : (ℓ₀:ℝ) ≤ j := by
    linarith only [hℓ,h₄,mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) hl₂',
      mul_le_of_le_one_left hl.le hρ'.le]
  refine ⟨D,M,h₁,by linarith only [h₂,hL],Nat.le_ceil _,l,
    fun i k => ?_,fun i => ?_⟩
  · unfold l
    omega
  have hj : j ≤ l i := Nat.le_add_right _ _
  have hi : (l i:ℝ) ≤ j+(M:ℝ) := by
    exact_mod_cast (show l i ≤ j+M from Nat.add_le_add_left (Nat.sub_le _ _) _)
  have hu : (l i:ℝ) * log 2 ≤ (1-ρ/4)*L := by
    linarith only [mul_le_mul_of_nonneg_right hi hp.le,h₅,hl₂',ht,h₃,
      mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) M) hl₂']
  refine ⟨le_trans (by exact_mod_cast h₆) hj,?_,
    h₄.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp.le),hu⟩
  have hh : (l i:ℝ)+1 < D := by
    linarith only [hu,h₁,ht,hL,mul_le_mul_of_nonneg_left hl₂ (Nat.cast_nonneg (α := ℝ) (l i))]
  exact_mod_cast hh

private theorem covers {j : ℕ} (hn : 1 < (n:ℝ)) (hG : G ≤ n)
    (hN : N ≤ n^2) (hD : 8*log n ≤ D) (hj : (dyad j:ℝ) ≤ G*N) : j < D := by
  have hn' := zero_lt_one.trans hn
  have h : (dyad j:ℝ) ≤ (n:ℝ)^3 := by
    have hN' : (N:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hN
    exact hj.trans ((mul_le_mul hG hN' N.coe_nonneg hn'.le).trans_eq
      (by ring))
  have hh := log_le_log (NNReal.coe_pos.mpr (dyad_pos j)) h
  rw [dyad_real,log_pow,log_pow] at hh
  norm_num at hh
  have hv := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j)
  have hu : (j:ℝ) < D := by linarith only [hD,hh,hv,log_pos hn]
  exact_mod_cast hu


structure Schedule (n N : ℝ≥0) (ρ G D₀ w₀ : ℝ) (d l₀ : ℕ) (g : Grid D M) : Prop where
  many : ρ/8*log n ≤ M
  few : (D:ℝ) ≤ 20*log n
  depth : g.depth = d
  start : ∀ i, l₀ ≤ g.level i
  width : ∀ i, (g.window i).width = ⌊D₀*spatialWidth (2^g.level i)⌋₊
  gate : ∀ i, (g.window i).gate = ⌊w₀*spatialWidth (2^g.level i)⌋₊
  low : ∀ i, n^(1-ρ/2) ≤ 2^g.level i
  high : ∀ i, (2:ℝ≥0)^g.level i ≤ n^(1-ρ/4)
  room : ∀ i, 32*(dyad (g.level i):ℝ) ≤ (n:ℝ)^(1-ρ/8)
  cover : ∀ ⦃j : ℕ⦄, (dyad j:ℝ) ≤ G*N → j < D

theorem schedule {D₀ : ℝ} {d : ℕ} (hρ : 0 < ρ) (hρ' : ρ < 1) (hD : 1 ≤ D₀)
    (hd : 1 ≤ d) (G w₀ : ℝ) (l₀ : ℕ) :
    ∀ᶠ n : ℝ≥0 in atTop, ∀ N : ℝ≥0, N ≤ n^2 →
      ∃ (D M : ℕ) (g : Grid D M), Schedule n N ρ G D₀ w₀ d l₀ g := by
  let L := max d l₀
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hl := tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually_gt_atTop 1,ht.eventually_ge_atTop G,hl.eventually_ge_atTop 1,
    hl.eventually_ge_atTop (2*L), (hl.const_mul_atTop hρ).eventually_ge_atTop 16,
    ((tendsto_rpow_atTop (show 0 < ρ/8 by positivity)).comp ht).eventually_ge_atTop 32]
    with n hn hg hh hL h₁ h₂ N hN
  change 1 < (n:ℝ) at hn
  change 32 ≤ (n:ℝ)^(ρ/8) at h₂
  obtain ⟨D,M,ha,hb,hc,l,he,hl'⟩ := select_level hρ hρ' (L := log (n:ℝ)) hh h₁ L hL
  let w := fun i => (⟨2^l i,2^(l i-d),⌊D₀*spatialWidth (2^l i)⌋₊,
    ⌊w₀*spatialWidth (2^l i)⌋₊,pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)⟩ : Window)
  have hw : Antitone (fun i => (w i).width) := by
    intro i j hij
    have h₀ : l j ≤ l i := by
      have := he i j
      have : i.val ≤ j.val := hij
      omega
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left
      (spatialWidth_mono (dyad_pos _) (dyad_mono h₀)) (zero_le_one.trans hD))
  let g : Grid D M := ⟨l,w,d,hd,fun i => (le_max_left d l₀).trans (hl' i).1,
    fun i => (hl' i).2.1,he,fun _ => rfl,fun _ => rfl,hw⟩
  have hn' := zero_lt_one.trans hn
  have hhi (i : Fin M) : dyad (l i) ≤ n^(1-ρ/4) := (powers hn' _).2.mpr (hl' i).2.2.2
  refine ⟨D,M,g,hc,hb,rfl,fun i => (le_max_right d l₀).trans (hl' i).1,fun _ => rfl,
    fun _ => rfl,fun i => (powers hn' _).1.mpr (hl' i).2.2.1,hhi,fun i => ?_,
    fun _ => covers hn hg hN ha⟩
  have hh' := NNReal.coe_le_coe.mpr (hhi i)
  rw [NNReal.coe_rpow] at hh'
  rw [show (1:ℝ)-ρ/8 = ρ/8+(1-ρ/4) by ring,rpow_add hn']
  exact mul_le_mul h₂ hh' (NNReal.coe_nonneg _) (by positivity)

theorem polylog {τ : ℝ} (hρ : ρ < 1) (hτ : 0 < τ) (b : ℝ) :
    ∀ᶠ n : ℝ≥0 in atTop, (log (n:ℝ))^b ≤ n ∧
      ∀ i, n^(1-ρ/2) ≤ dyad i → 5*(log (n:ℝ))^b ≤ τ * beta (dyad i) := by
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [Annulus.log_absorb one_pos one_pos b,
    Annulus.polylog_slack (show 0 < (1:ℝ)-ρ/2 by linarith) (b+1),
    (tendsto_log_atTop.comp ht).eventually_ge_atTop (5/τ)]
    with n hn hh hl
  change 5/τ ≤ log (n:ℝ) at hl
  have hl' := lt_of_lt_of_le (by positivity) hl
  refine ⟨by rwa [one_mul,rpow_one] at hn,fun i hi => ?_⟩
  have h := hh (dyad i) (dyad_ge _) (by simpa using NNReal.coe_le_coe.mpr hi)
  rw [rpow_add hl',rpow_one] at h
  linarith only [mul_le_mul_of_nonneg_left h hτ.le,
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hτ).mp hl) (rpow_nonneg hl'.le b)]

end
end KPZ.Encounter
