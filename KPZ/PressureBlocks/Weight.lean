module

public import KPZ.PressureBlocks.Pieces
public import KPZ.Speed

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Witness Real
open scoped Witness

def factor (a : ℝ) := ENNReal.ofReal (exp a)

@[simp] theorem factor_zero : factor 0 = 1 := by simp [factor]

theorem factor_add (a b : ℝ) : factor (a+b) = factor a * factor b := by
  rw [factor,factor,factor,exp_add,ENNReal.ofReal_mul (exp_pos _).le]

theorem factor_mono : Monotone factor :=
  fun _ _ h => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr h)

theorem factor_pow (a : ℝ) (n : ℕ) : factor a ^ n = factor (n*a) := by
  rw [factor,factor,exp_nat_mul,ENNReal.ofReal_pow (exp_pos _).le]

def gain (z : ℝ) (m k : ℕ) := factor (z*(k-speed*m))

def free (z : ℝ) (S U : Set ℤ) (r : Rows) :=
  ⨆ m, ⨆ k, ⨆ _ : Visit r S U m k, gain z m k

def fixed (z : ℝ) (S U : Set ℤ) (r : Rows) :=
  ⨆ x ∈ S, ⨆ y ∈ U, ⨆ k, ⨆ _ : Leg r.flatten x y k, gain z r.length k

def meanFree (D : Box) (n : ℕ) (z : ℝ) (S U : Set ℤ) :=
  ∫⁻ r, free z S U r ∂law D n

def meanFixed (D : Box) (n : ℕ) (z : ℝ) (S U : Set ℤ) :=
  ∫⁻ r, fixed z S U r ∂law D n

variable {z : ℝ} {x y t : ℤ} {r : Rows} {m k : ℕ} {S U : Set ℤ} {b : ℝ≥0∞}

theorem free_le (h : ∀ m k, Visit r S U m k → gain z m k ≤ b) : free z S U r ≤ b :=
  iSup_le fun m => iSup_le fun k => iSup_le (h m k)

theorem Visit.weight (h : Visit r S U m k) (z : ℝ) : gain z m k ≤ free z S U r :=
  le_iSup_of_le m (le_iSup_of_le k (le_iSup_of_le h le_rfl))

theorem free_rising (z : ℝ) (S U : Set ℤ) : Rising (free z S U) :=
  fun _ _ h => free_le fun _ _ hv => (hv.mono h).weight z

theorem fixed_le (h : ∀ x ∈ S, ∀ y ∈ U, ∀ k,
    Leg r.flatten x y k → gain z r.length k ≤ b) : fixed z S U r ≤ b :=
  iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
    iSup_le fun k => iSup_le (h x hx y hy k)

theorem leg_fixed (z : ℝ) (hx : x ∈ S) (hy : y ∈ U) (h : Leg r.flatten x y k) :
    gain z r.length k ≤ fixed z S U r :=
  le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy
    (le_iSup_of_le k (le_iSup_of_le h le_rfl)))))

theorem fixed_free (z : ℝ) (S U : Set ℤ) (r : Rows) : fixed z S U r ≤ free z S U r := by
  apply fixed_le
  intro x hx y hy k hl
  exact Visit.weight ⟨r,⟨[],[],by simp⟩,rfl,x,hx,y,hy,hl⟩ _

theorem meanFixed_le_free (D : Box) (n : ℕ) (z : ℝ) (S U : Set ℤ) :
    meanFixed D n z S U ≤ meanFree D n z S U :=
  lintegral_mono (fixed_free _ _ _)

theorem free_cut (hz : 0 ≤ z) (ht : ∀ x ∈ S, ∀ y ∈ U, Intervenes x t y) (r : Rows) :
    free z S U r ≤ factor (z*speed)*peak Cut (free z S {t}) (free z {t} U) r := by
  apply free_le
  intro m k h
  obtain ⟨p,q,i,j,a,b,hc,hp,hq,hl,hk⟩ := h.intermediate ht
  have hs : gain z m k ≤ factor (z*speed)*(gain z i a * gain z j b) := by
    rw [gain,gain,gain,← factor_add,← factor_add]
    apply factor_mono
    have h₁ : (i:ℝ)+j ≤ m+1 := by exact_mod_cast hl
    have h₂ : (k:ℝ) ≤ a+b := by exact_mod_cast hk
    linarith only [mul_le_mul_of_nonneg_left h₂ hz,
      mul_le_mul_of_nonneg_left h₁ (mul_nonneg hz speed_pos.le)]
  exact hs.trans (mul_le_mul_right ((mul_le_mul' (hp.weight _) (hq.weight _)).trans
    (le_peak _ _ hc)) _)

theorem meanFree_cut (D : Box) (n : ℕ) (hz : 0 ≤ z)
    (ht : ∀ x ∈ S, ∀ y ∈ U, Intervenes x t y) :
    meanFree D n z S U ≤ factor (z*speed)*(meanFree D n z S {t} * meanFree D n z {t} U) := by
  unfold meanFree
  refine (lintegral_mono (free_cut hz ht)).trans ?_
  rw [lintegral_const_mul _ Measurable.of_discrete]
  exact mul_le_mul_right (cut_product D n (free_rising _ _ _) (free_rising _ _ _)) _

end
end KPZ.PressureBlocks
