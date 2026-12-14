module

public import KPZ.Panels.Endpoints
public import KPZ.Panels.LongBudget

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull

variable {J P T N i : ℕ} {c : Setup} {X : ℤ → ℤ} {A : ℕ → Marked}
  {ω : Inputs} {h K ε Z : ℝ}

theorem blocks_interior (hT : 2*J < T) (hN : 4*T ≤ N) (hi : i ≤ blocks N T) :
    i*T + 2*J < N := by
  have ht : 0 < T := by omega
  have hm := blocks_trim ht hN
  have hy := Nat.div_mul_le_self N T
  rw [← hm,Nat.add_mul] at hy
  have := Nat.mul_le_mul_right T hi
  omega

theorem time_shift {G : ℕ → ℝ} (hm : Monotone G) (h₀ : G 0 = 0) (h₁ : G (N/T) ≤ Z)
    (ht : 0 < T) (hN : 4*T ≤ N) :
    ∑ i ∈ Finset.range (blocks N T), (G (i+3)-G i) ≤ 3*Z := by
  rw [← blocks_trim ht hN] at h₁
  simpa only [Nat.cast_ofNat] using
    shift_budget (N := blocks N T+2) (n := blocks N T) (k := 3) hm h₀ h₁ le_rfl

theorem block_charge (hs : Spacing J P) (hx : steps X) (hT : 2*J < T)
    (hN : 4*T ≤ N) (hb : LongBudget c P ω X N T |h| K Z) :
    ∃ a b, Active c P ω X N a ∧ Active c P ω X N b ∧
      index c a ≤ 4*T ∧ N ≤ index c b+4*T ∧
      h*((c.column b.point:ℝ)-c.column a.point)-K*((index c b:ℝ)-index c a) ≤
        debit c X ω b-debit c X ω a + 3*Z := by
  obtain ⟨G,hm,h₀,h₁,hg⟩ := hb
  obtain ⟨A,hA⟩ := anchors hs ω hx N c
  let a (i : ℕ) := A (i*T)
  let H (i : ℕ) := h*c.column (a i).point-K*index c (a i)-debit c X ω (a i)
  have hr (i) (hi : i ≤ blocks N T) :
      Active c P ω X N (a i) ∧ i*T ≤ index c (a i) ∧ index c (a i) ≤ i*T+2*J :=
    hA _ (blocks_interior hT hN hi)
  have he (i) (hi : i < blocks N T) : H (i+1)-H i ≤ G (i+3)-G i := by
    obtain ⟨ha,h₂,h₃⟩ := hr i hi.le
    obtain ⟨hb,h₄,h₅⟩ := hr (i+1) hi
    have ht : index c (a i) < index c (a (i+1)) := by rw [Nat.succ_mul] at h₄; omega
    have hu : index c (a (i+1)) < (i+3)*T := by
      rw [Nat.succ_mul] at h₅
      rw [Nat.add_mul]
      omega
    have hw := hg i hi _ _ ha hb (index_lt ha hb ht).le h₂ hu
    have hq := le_abs_self (h*((c.column (a (i+1)).point:ℝ)-c.column (a i).point))
    rw [abs_mul] at hq
    unfold travel at hw
    unfold H
    linarith only [hw,hq]
  have hℓ : 0 < T := by omega
  have he' := (Finset.sum_le_sum (s := Finset.range (blocks N T)) fun i hi =>
    he i (Finset.mem_range.mp hi)).trans
      (time_shift hm h₀ h₁ hℓ hN)
  rw [Finset.sum_range_sub] at he'
  obtain ⟨ha,_,ha'⟩ := hr 0 (Nat.zero_le _)
  obtain ⟨hb,hb',_⟩ := hr (blocks N T) le_rfl
  refine ⟨_,_,ha,hb,by simp only [zero_mul] at ha'; omega,
    by have := blocks_lower N hℓ; omega,?_⟩
  unfold H at he'
  linarith only [he']

theorem long_det (c : Setup) (hs : Spacing J P) (hT : 2*J < T)
    (h K : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ ω X Z, steps X → LongBudget c P ω X N T |h| K Z →
      h*displacement c X N-K*N ≤ payment c X N ω + 3*Z + ε*N := by
  obtain ⟨D,hd,hD⟩ := endpoints c
  let r := 4*T
  let E := D*(r+1:ℝ)
  filter_upwards [eventually_ge_atTop (4*T),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (((|h|+|K|+1)*E)/ε))] with N hN hN'
  intro ω X Z hx hb
  obtain ⟨a,b,ha,hb,hr,hs',he⟩ := block_charge hs hx hT hN hb
  obtain ⟨hp,hx,ht⟩ := hD X P ω N a b r hx ha hb hr hs'
  have h₁ := mul_le_mul_of_nonneg_left hx (abs_nonneg h)
  have h₂ := mul_le_mul_of_nonneg_left ht (abs_nonneg K)
  rw [← abs_mul,abs_le] at h₁ h₂
  have h₃ := (div_le_iff₀ hε).mp hN'
  unfold E at h₃
  linarith only [h₁.2,h₂.1,h₃,he,(abs_le.mp hp).1]

end
end KPZ.Panels
