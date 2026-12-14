module

public import KPZ.PressureBlocks.Window

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real
open scoped Witness

namespace Failure

variable {α ρ θ δ ε : ℝ}

theorem long_line (hα : 0 < α) (hρ : 0 < ρ) (hθ : 6 ≤ θ) :
    ∀ᶠ F in large α ρ, ∀ n : ℕ, 2*n ≤ F.m → ∀ l : ℤ, 50/chance 4*F.W ≤ l →
      LineBound n l (θ/F.a) := by
  have hθ' : 0 < θ := by linarith
  filter_upwards [moment_bound hα hρ hθ' 1 (by positivity : 0 < exp (-4)/4),
    vertical (by norm_num : (0:ℝ) < 1/16),tendsto_K.eventually_ge_atTop (exp 1),
    tendsto_m.eventually_ge_atTop 16] with F hm hv hk ht n hn l hl D x y hxy
  by_contra! h
  have hp := hm.free_chance (show 4+2 ≤ θ*1 by linarith) (show n ≤ F.m by omega)
    (short_singleton F.W_pos.le x) h
  rw [one_mul] at hp
  let i := F.m/8
  let H := i+n+i
  have hi : 1/16*F.t ≤ (i:ℝ) := by
    have hi : F.m ≤ 16*i := by unfold i; omega
    have : F.t ≤ 16*(i:ℝ) := by unfold t; exact_mod_cast hi
    linarith
  have hh : H < F.m := by unfold H i; omega
  have hd : i+n ≤ H := Nat.le_add_right _ _
  have he : chance 4 ≤ 4 * (clocks H).real (offer H x y (9*F.a)) := by
    apply hp.trans
    apply attach_window (s := 4*F.a) hd D _ _ (by linarith)
    · exact fun j hj hj' => hv j (hi.trans (Nat.cast_le.mpr hj)) (by omega) _
    · intro j hj hj'
      apply hv _ _ (by omega)
      exact hi.trans (Nat.cast_le.mpr (by unfold H at hj; omega))
  have hfar : 50/chance 4*F.W ≤ |(y:ℝ)-x| := by
    apply hl.trans
    rw [← Int.cast_sub,← Int.cast_abs]
    apply Int.cast_le.mpr
    rcases hxy with h|h
    · exact (show l ≤ y-x by omega).trans (le_abs_self _)
    · exact (show l ≤ -(y-x) by omega).trans (neg_le_abs _)
  have h₁ := mul_le_mul he hfar (by have := F.W_pos; have := chance_pos 4; positivity)
    (by positivity)
  have h₂ := F.off_axis (s := H) (by unfold H i; omega) hh hk x y
  rw [← mul_assoc,mul_div_cancel₀ _ (chance_pos 4).ne'] at h₁
  linarith only [h₁,h₂,F.W_pos]

def binWidth (F : Failure α ρ) (δ : ℝ) : ℤ := ⌈δ*F.W⌉

theorem binWidth_lower (F : Failure α ρ) (δ : ℝ) : δ*F.W ≤ F.binWidth δ :=
  Int.le_ceil _

theorem binWidth_pos (F : Failure α ρ) (hδ : 0 < δ) : 0 < F.binWidth δ :=
  Int.cast_pos (R := ℝ) |>.mp ((mul_pos hδ F.W_pos).trans_le (F.binWidth_lower δ))

theorem binWidth_upper (hδ : 0 < δ) :
    ∀ᶠ F in large α ρ, (F.binWidth δ:ℝ) ≤ 2*δ*F.W := by
  filter_upwards [(tendsto_W.const_mul_atTop hδ).eventually_ge_atTop 1] with F h
  unfold binWidth
  linarith [Int.ceil_lt_add_one (δ*F.W)]

theorem fixed_cells (hα : 0 < α) (hρ : 0 < ρ) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    ∃ p : ℝ, 0 < p ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ F in large α ρ, ∀ n : ℕ, 0 < n → 2*n ≤ F.m → ∃ i j : ℤ,
        p ≤ (clocks n).real (offers n (cell (F.binWidth δ) i) (cell (F.binWidth δ) j) (ε*F.a)) := by
  let d : ℤ := ⌈50/chance 4/δ⌉
  have hd : 50/chance 4/δ ≤ (d:ℝ) := Int.le_ceil _
  have hd' : 0 < (d:ℝ) := by have := chance_pos 4; exact lt_of_lt_of_le (by positivity) hd
  have hd₀ : 0 < d := by exact_mod_cast hd'
  let L := threshold d
  refine ⟨chance L,chance_pos _,?_⟩
  intro ε hε
  let θ := max 6 ((L+2)/ε)
  have hθ : 6 ≤ θ := le_max_left _ _
  have hθ' : 0 < θ := by linarith
  have he : L+2 ≤ θ*ε := (div_le_iff₀ hε).mp (le_max_right _ _)
  filter_upwards [long_line hα hρ hθ,local_bound hα hρ hθ',tilt_small θ,
    moment_bound hα hρ hθ' ε (by positivity : 0 < exp (-L)/4),binWidth_upper hδ]
    with F hl hb hz hm hw n hn hn'
  let w := F.binWidth δ
  have hw' : (w:ℝ) ≤ F.W :=
    hw.trans (mul_le_of_le_one_left F.W_pos.le (by linarith))
  have hfar : 50/chance 4*F.W ≤ ((d*w:ℤ):ℝ) := by
    rw [Int.cast_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left (F.binWidth_lower δ) hd'.le)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hd) F.W_pos.le
  have hnm : n ≤ F.m := by omega
  obtain ⟨D,i,j,hh⟩ := (hb _ hnm w hw').fixed_large (F.binWidth_pos hδ) hn
    (div_pos hθ' F.a_pos).le hz hd₀ (hl n hn' _ hfar)
  exact ⟨i,j,hm.fixed_chance he hnm (short_cell hw' _) hh⟩

end Failure

end
end KPZ.PressureBlocks
