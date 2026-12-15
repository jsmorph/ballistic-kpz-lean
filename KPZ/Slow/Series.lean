module

public import KPZ.Slow.Payment

@[expose] public section

namespace KPZ.SlowIntervals

open MeasureTheory Set Filter Penalty Road Local Junction Tests Activation Trials Access
open scoped Classical
noncomputable section

variable {c : Setup} {J P T B t R r Q m N i : ℕ} {z x : Point} {ω : Inputs}
  {k : ℤ} {H p A v u L ε : ℝ} {Z : Finset Point} {S : Set Point} {G D : Inputs → ℝ}
variable {Y : Inputs → ℤ → ℤ} {start₀ a j d : ℕ} {F : ℕ → ℝ} {b δ : ℝ}

variable {W : ∀ j, Window c Y T B t R m (a+j*m) L}

theorem divide {I : Finset ℕ} {f h : ℕ → ℝ} (hm : 0 < m) (hi : I ⊆ Finset.range N)
    (hf : ∀ i, f i ≤ 1)
    (hh : ∀ j, ∀ U ⊆ I, U ⊆ Finset.Ico (a+j*m) (a+j*m+m) → ∑ i ∈ U, f i ≤ h j) :
    ∑ i ∈ I, f i ≤ (a:ℝ) + ∑ j ∈ Finset.range (N/m+1), h j := by
  let g := fun i : ℕ => (i-a)/m
  let V := I.filter fun i => ¬ i < a
  have ht : ∀ i ∈ V, g i ∈ Finset.range (N/m+1) := by
    intro i hv
    have hn := Finset.mem_range.mp (hi (Finset.mem_filter.mp hv).1)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  rw [← Finset.sum_filter_add_sum_filter_not I (fun i => i < a)]
  apply add_le_add
  · apply (Finset.sum_le_card_nsmul _ _ 1 (fun i _ => hf i)).trans
    rw [nsmul_eq_mul,mul_one]
    have he : (I.filter fun i => i < a) ⊆ Finset.range a :=
      fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
    exact Nat.cast_le.mpr ((Finset.card_le_card he).trans_eq (Finset.card_range _))
  rw [← Finset.sum_fiberwise_of_maps_to ht f]
  apply Finset.sum_le_sum
  intro j _
  apply hh j _ ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  intro i h
  obtain ⟨hv,rfl⟩ := Finset.mem_filter.mp h
  have hx := (Finset.mem_filter.mp hv).2
  have hl := Nat.div_mul_le_self (i-a) m
  have hu := Nat.lt_mul_div_succ (i-a) hm
  rw [mul_comm,Nat.succ_mul] at hu
  simp only [Finset.mem_Ico,g]
  omega

def total (W : ∀ j, Window c Y T B t R m (a+j*m) L)
    (P r Q : ℕ) (v u : ℝ) (N : ℕ) (ω : Inputs) :=
  ∑ j ∈ Finset.range ((N/T)/m+1), (W j).bill P r Q v u ω

theorem total_int (W : ∀ j, Window c Y T B t R m (a+j*m) L)
    (P r Q : ℕ) (v u : ℝ) (N : ℕ) :
    Integrable (total W P r Q v u N) (inputs c.Λ) :=
  integrable_finsetSum _ fun j _ => (W j).bill_int _ _ _ _ _

theorem total_nonneg (W : ∀ j, Window c Y T B t R m (a+j*m) L)
    (P r Q : ℕ) (v u : ℝ) (N : ℕ) :
    ∀ᵐ ω ∂inputs c.Λ, 0 ≤ total W P r Q v u N ω := by
  filter_upwards [ae_all_iff.mpr fun j => (W j).bill_nonneg P r Q v u] with ω hω
  exact Finset.sum_nonneg fun j _ => hω j

namespace Parameters

variable (h : Parameters J P T B t R r Q b v H u A)
include h

theorem net (W : ∀ j, Window c Y T B t R m (a+j*m) L) (hm : 0 < m) :
    ∀ᵐ ω ∂inputs c.Λ, ∀ N F, Panels.steps (Y ω) → Monotone F →
      Controls c P N (Y ω) ω F →
      ∑ i ∈ Trace.slow c (Y ω) b N T, owed c P T B t R r Q v u H A Y F ω i ≤
        a + total W P r Q v u N ω := by
  filter_upwards [ae_all_iff.mpr fun j => h.window_sum (W j)] with ω hω N F hy hF hC
  exact divide hm (Finset.filter_subset _ _) (h.owed_le _ _ _ hF) (fun j => hω j N F hy hF hC)

theorem total_bound (W : ∀ j, Window c Y T B t R m (a+j*m) L) (hN : m*T ≤ N)
    (hε : 0 < ε) (he : rate R Q L r ≤ ε) :
    T*(∫ ω, total W P r Q v u N ω ∂inputs c.Λ) ≤ 2*ε*N := by
  have h₁ : ((N/T)/m+1)*m*T ≤ 2*N := by
    rw [Nat.succ_mul,Nat.add_mul]
    have := (Nat.mul_le_mul_right T (Nat.div_mul_le_self (N/T) m)).trans
      (Nat.div_mul_le_self N T)
    omega
  have h₂ : (↑((N/T)/m+1:ℕ):ℝ)*m*T ≤ 2*N := by exact_mod_cast h₁
  unfold total
  rw [integral_finsetSum _ (fun j _ => (W j).bill_int _ _ _ _ _)]
  have h₃ := Finset.sum_le_sum (s := Finset.range ((N/T)/m+1)) fun j _ =>
    (h.window_mean (W j)).trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg m))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h₃
  linarith only [mul_le_mul_of_nonneg_left h₂ hε.le,
    mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) T)]

end Parameters

end
end KPZ.SlowIntervals
