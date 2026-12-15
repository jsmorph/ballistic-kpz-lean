module

public import KPZ.Sharp.Size

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Junction Hull Panels Lower

variable {g : Grid} {c : Setup} {ω : Inputs} {X : ℤ → ℤ}
  {J P h L m H N : ℕ} {M : ℕ → Marked} {I : ℕ → ℤ}
  {a : Fin g.rows} {A B ζ α δ η : ℝ} {F : ℕ → ℝ}

def EndCost (g : Grid) (c : Setup) (J P h N : ℕ) (ζ : ℝ) :=
  ∀ Y ω W M I, Schedule g c Y J P h ω M I → N = W*h+h → steps Y →
    debit c Y ω (M W)-debit c Y ω (M 0) ≤ payment c Y N ω+ζ/64*N

theorem endCost_eventually (g : Grid) (c : Setup) (J P h : ℕ) (hz : 0 < ζ) :
    ∀ᶠ N : ℕ in atTop, EndCost g c J P h N ζ := by
  obtain ⟨D,_,hd⟩ := endpoints c
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (D*(h+1:ℝ)/(ζ/64)))] with N hn
  intro Y ω W M I s hN hy
  apply (s.charge hy D (fun X P ω N a b r hx ha hb hl hr => (hd X P ω N a b r hx ha hb hl hr).1)
    hN).trans
  exact add_le_add le_rfl (by rw [mul_comm (ζ/64)]; exact (div_le_iff₀ (by positivity)).mp hn)

theorem exclude (hs : Spacing J P) (hg : FrameAt g c) (hh : 4*J+100 ≤ h)
    (s : Settings ζ α A B δ h ((m:ℝ)+1) H)
    (hH : H = (m+1)*h) (hL : 0 < L) (hN : N = L*H+h)
    (hx : steps X) (hm : Monotone F) (hf : Bound g c X N F)
    (hz : ∑ i ∈ Finset.range L, rise g F H i ≤ δ*L)
    (hpay : payment c X N ω ≤ ζ/64*N)
    (he : EndCost g c J P h N ζ) (hu : Safe g c P N ω X α (ζ/64))
    (hv : ζ/2*(L*H:ℝ) ≤
      ∑ i ∈ Finset.range L, planned g c H A B a (rowPoint g c X H i) ω) : False := by
  let Y := moved g c a X
  let ξ := shift (move g c a) ω
  have hy : steps Y := moved_steps hx _ _ _
  obtain ⟨M,I,hc⟩ := schedule_exists hs hg hy ξ hh
  have hn : N = L*(m+1)*h+h := by rw [hN,hH,Nat.mul_assoc]
  have hl : (L:ℝ)*H ≤ N := by exact_mod_cast (show L*H ≤ N by omega)
  obtain ⟨S,hS,q,hq,hq',hb⟩ := retain hc hg hf hm hx hH (by omega : L*H ≤ N) s.pos.le s.cap
  have hr := s.retained (Nat.cast_nonneg L) hz
    ((sub_le_sub (sub_le_sub hv le_rfl) le_rfl).trans hq)
  have hl' : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hw := s.omitted_small hl'.le hz hl ((show 0 ≤ ζ/4*(L*H:ℝ) from
    mul_nonneg (by have := s.level; positivity) (by positivity)).trans hr) hq'
  have ht := hu a S M (fun t => M (t+1)) (hc.family hn hS) ((hc.time_used S).trans hw)
  have hd := he Y ξ _ M I hc hn hy
  have hf' : payment c Y N ξ ≤ ζ/64*N := by
    unfold Y ξ
    rw [payment_moved]
    exact hpay
  have hn' : (N:ℝ) ≤ 2*(L*H:ℝ) := by
    have h₁ : h ≤ H := hH.symm ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
    have h₂ := h₁.trans (Nat.le_mul_of_pos_left H hL)
    exact_mod_cast (show N ≤ 2*(L*H) by omega)
  exact s.conflict hl' hn' hr (hb.trans
    (add_le_add (hd.trans (add_le_add hf' le_rfl)) ht))

end
end KPZ.Sharp
