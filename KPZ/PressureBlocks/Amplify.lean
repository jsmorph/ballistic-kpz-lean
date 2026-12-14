module

public import KPZ.PressureBlocks.Trip

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Barrier Calibration Fields Real

namespace Failure

variable {α ρ δ ε γ p : ℝ}

theorem long_times (hδ : 0 < δ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ F in large α ρ, ∀ n : ℕ, δ*F.t ≤ n → P n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [(tendsto_t.const_mul_atTop hδ).eventually_ge_atTop N] with F ht n hn
  exact hN _ (Nat.cast_le.mp (ht.trans hn))

theorem power_le (hε : 0 < ε) :
    ∀ᶠ F in large α ρ, ∀ n : ℕ, n ≤ F.m → (n:ℝ)^α ≤ ε*F.a := by
  filter_upwards [tendsto_K.eventually_ge_atTop (1/ε)] with F h n hn
  rw [a,← mul_assoc]
  have ha : 1 ≤ ε*F.A := (div_le_iff₀' hε).mp (h.trans F.hA)
  apply le_trans _ (le_mul_of_one_le_left (rpow_pos_of_pos F.t_pos α).le ha)
  exact rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hn) F.alpha.le

theorem tiny (hα : 0 < α) (hρ : 0 < ρ) (hε : 0 < ε) (hp : 0 < p) :
    ∀ᶠ F in large α ρ, ∀ n : ℕ, n ≤ F.m → ∀ S U : Set ℤ,
      Short S F.W ∨ Short U F.W →
      (grid 1 n).real (link (block 0 n S) (block 0 n U) (-(ε*F.a))) ≤ p := by
  obtain ⟨L,_,hs⟩ := savings hα hρ hε
  have he := tendsto_exp_neg_atTop_nhds_zero.const_mul L
  rw [mul_zero] at he
  have hh := he.eventually (gt_mem_nhds hp)
  filter_upwards [hs,((tendsto_K.atTop_div_const (by norm_num : (0:ℝ)<2)).atTop_mul_const hε).eventually hh]
    with F hs hh n hn S U hSU
  apply (hs _ hn _ _ hSU _ le_rfl).trans
  rw [neg_mul]
  exact hh.le

theorem passage (hα : 0 < α) (hρ : 0 < ρ) (hε : 0 < ε) (hp : 0 < p) :
    ∀ᶠ F in large α ρ, ∀ n : ℕ, n ≤ F.m → ∀ S U : Set ℤ,
      Short S F.W → Short U F.W → p ≤ (clocks n).real (offers n S U (ε*F.a)) →
      (grid 1 n).real {ω | ¬Passage ω S U (3*ε*F.a)} ≤ 1-p/2 := by
  filter_upwards [tiny hα hρ hε (by positivity : 0 < p/4)] with F h n hn S U hS hU he
  rw [show 3*ε*F.a = ε*F.a+2*(ε*F.a) by ring]
  rw [show {ω : Sample n | ¬Passage ω S U (ε*F.a+2*(ε*F.a))} =
    {ω : Sample n | Passage ω S U (ε*F.a+2*(ε*F.a))}ᶜ from rfl,
    probReal_compl_eq_one_sub (passage_measurable _ _ _)]
  linarith only [he,passage_chance n S U (ε*F.a) (ε*F.a),
    h _ hn S Set.univ (Or.inl hS),h _ hn Set.univ U (Or.inr hU)]

theorem amplify (hl : 0 < loss (1/4)) (hα : 0 < α) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hp : 0 < p) (hp' : p ≤ 1) (hγ : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ F in large α ρ, ∀ n : ℕ, δ*F.t ≤ n → n ≤ F.m →
      ∀ (S : Box) (U : Set ℤ), S.Nonempty → S ⊆ band 0 ((n:ℝ)^2) →
      Short S F.W → Short U F.W → p ≤ (clocks n).real (offers n S U (ε*F.a)) →
      1/2 ≤ (clocks n).real (offers n S U (γ*F.a)) := by
  obtain ⟨K,hK,h⟩ := signed_barrier hl le_rfl ENNReal.one_ne_top
    (by linarith : 0 ≤ 1-p/2) (by linarith)
  let ε := γ/(6*K)
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,hε,?_⟩
  have hv := speed_pos
  filter_upwards [passage hα hρ hε hp,long_times hδ (h _ hα),power_le (mul_pos
    (show (0:ℝ)<3 by norm_num) hε),price_small (by positivity : 0 < speed*δ/γ)]
    with F hs hh hw ha n hn hn' S U hS hS' h₁ h₂ he
  have hb := hh _ hn _ (hw _ hn') S U hS hS' (hs _ hn' _ _ h₁ h₂ he)
  apply offers_of_bound hb (mul_pos hγ F.a_pos)
  · unfold ε
    apply le_of_eq
    field_simp
    ring
  apply le_trans _ (mul_le_mul_of_nonneg_left hn hv.le)
  rw [← mul_assoc,← le_div_iff₀' hγ,← div_mul_eq_mul_div]
  exact ha.le

theorem no_offer (hl : 0 < loss (1/4)) (hα : 0 < α)
    (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ, 0 < ρ → ∀ᶠ F in large α ρ,
      (clocks F.m).real (offer F.m 0 F.x (ε*F.a)) < p := by
  obtain ⟨K,hK,h⟩ := mean_of_success hl (by linarith : 0 ≤ 1-p/2) (by linarith)
  let ε := 1/(3*K)
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,hε,?_⟩
  intro ρ hρ
  filter_upwards [passage hα hρ hε hp,tendsto_m.eventually (h _ hα),
    power_le (by positivity : 0 < 3*ε)] with F hs hh hw
  by_contra! he
  rw [← offers_singleton] at he
  have hb := hh _ (hw _ le_rfl) F.x (hs _ le_rfl _ _ (short_singleton F.W_pos.le _)
    (short_singleton F.W_pos.le _) he)
  apply F.bad.not_ge
  apply hb.trans
  unfold ε
  apply le_of_eq
  field_simp


theorem cell_shift (w i j : ℤ) :
    (Intervals.translation (-(i*w))).site '' cell w j = cell w (j-i) := by
  ext y
  change (∃ x ∈ cell w j, x + -(i*w) = y) ↔ y ∈ cell w (j-i)
  simp only [cell,Set.mem_Ico,add_mul,one_mul,sub_mul]
  constructor
  · rintro ⟨x,hx,rfl⟩
    omega
  · intro h
    exact ⟨y+i*w,by omega,by omega⟩

theorem cell_dist {x w i : ℤ} (hx : x ∈ cell w i) :
    |(x:ℝ)-(i*w:ℤ)| ≤ w := by
  obtain ⟨ha,hb⟩ := hx
  rw [← Int.cast_sub,← Int.cast_abs]
  apply Int.cast_le.mpr
  rw [add_mul,one_mul] at hb
  rw [abs_of_nonneg (sub_nonneg.mpr ha)]
  omega

theorem fixed_half (hl : 0 < loss (1/4)) (hα : 0 < α) (hρ : 0 < ρ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hγ : 0 < γ) :
    ∀ᶠ F in large α ρ, ∀ n : ℕ, 1/32*F.t ≤ (n:ℝ) → 2*n ≤ F.m →
      ∃ j : ℤ, 1/2 ≤ (clocks n).real
        (offers n (cell (F.binWidth δ) 0) (cell (F.binWidth δ) j) (γ*F.a)) := by
  obtain ⟨p,hp,he⟩ := fixed_cells hα hρ hδ hδ'
  have hp' : min p 1 ≤ 1 := min_le_right _ _
  obtain ⟨ε,hε,ha⟩ := amplify hl hα hρ (by norm_num : (0:ℝ)<1/32)
    (lt_min hp zero_lt_one) hp' hγ
  filter_upwards [he ε hε,ha,binWidth_upper hδ,tendsto_t.eventually_ge_atTop 1024]
    with F he ha hw ht n hn hn'
  have hn₁ : 32 ≤ (n:ℝ) := by linarith
  have hn₂ : 0 < n := by exact_mod_cast (by linarith : (0:ℝ)<n)
  let w := F.binWidth δ
  have hw₀ : 0 < w := F.binWidth_pos hδ
  have hw₁ : (w:ℝ) ≤ F.W := hw.trans (mul_le_of_le_one_left F.W_pos.le (by linarith))
  have hw₂ : (w:ℝ) ≤ (n:ℝ)^2 :=
    (hw₁.trans F.W_le).trans (by nlinarith)
  let S := Finset.Ico (0:ℤ) w
  have hS : (S : Set ℤ) = cell w 0 := by ext; simp [S,cell]
  have hS' : S.Nonempty := ⟨0,by simp [S,hw₀]⟩
  have hB : S ⊆ band 0 ((n:ℝ)^2) := by
    intro x hx
    apply mem_band.mpr
    have h : x ∈ cell w 0 := hS ▸ (show x ∈ (S:Set ℤ) from hx)
    simpa using (cell_dist h).trans hw₂
  obtain ⟨i,j,h⟩ := he _ hn₂ hn'
  rw [offers_symmetry (Intervals.translation (-(i*w))),cell_shift,cell_shift,sub_self] at h
  have hh := ha _ hn (by omega) S (cell w (j-i)) hS' hB
  rw [hS] at hh
  exact ⟨j-i,hh (short_cell hw₁ _) (short_cell hw₁ _) ((min_le_left _ _).trans h)⟩

end Failure

end
end KPZ.PressureBlocks
