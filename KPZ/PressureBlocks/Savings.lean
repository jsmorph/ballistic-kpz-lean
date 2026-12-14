module

public import KPZ.PressureBlocks.Cover

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real Barrier

variable {δ ρ α W r s t u p : ℝ} {S U : Set ℤ} {m n h H N M : ℕ}

theorem free_block (hδ : 0 < δ) (ht : 0 < t) (hh : δ*t ≤ h)
    (hn : (n:ℝ) ≤ t) (hd : n+3*h ≤ H)
    (X : Anchors S W N) (Y : Anchors U W M)
    (hc : ∀ i : ℕ, h ≤ i → i ≤ 2*h → ∀ x y : ℤ, |(y:ℝ)-x| ≤ W →
      1/2 ≤ (clocks i).real (offer i x y s))
    (hu : 0 ≤ u) (hr : s+(r+s) ≤ -u) (hp : 0 ≤ p)
    (hb : ∀ i j, ∀ k : ℕ, 0 < k → k ≤ H →
      (clocks k).real (offers k (X.sets i) (Y.sets j) (-u)) ≤ p) :
    (grid 1 n).real (link (block 0 n S) (block 0 n U) r) ≤
      4*(count δ*N*(count δ*M):ℕ)*p := by
  have hh' : 0 < h := by exact_mod_cast (mul_pos hδ ht).trans_le hh
  let f := fun a : Node => (roundTime h a.1, X.move a.2)
  let g := fun b : Node => (roundTime h b.1 + 3*h, Y.move b.2)
  let A := block h n S
  let B := block h n U
  have hA (a) (ha : a ∈ A) : a.1 ≤ H := ha.1.2.trans (by omega)
  have hg (b) (_ : b ∈ B) : b.1 ≤ (g b).1 :=
    (roundTime_ge hh').trans (Nat.add_le_add_left (by omega) _)
  have hB (b) (hb : b ∈ B) : (g b).1 ≤ H := by
    change roundTime h b.1 + 3*h ≤ H
    have := (roundTime_le hb.1.1).trans hb.1.2
    omega
  have h₁ (a) (ha : a ∈ A) : 1/2 ≤ (grid 1 H).real (deal (f a) a s) := by
    have ht₁ := roundTime_le ha.1.1
    have ht₂ := roundTime_ge (i := a.1) hh'
    rw [deal_prob (show (f a).1 ≤ a.1 from (Nat.le_add_right _ h).trans ht₁) (hA _ ha)]
    dsimp only [f]
    apply hc _ (by omega) (by omega)
    rw [abs_sub_comm]
    exact X.close _ ha.2
  have h₂ (b) (hb : b ∈ B) : 1/2 ≤ (grid 1 H).real (deal b (g b) s) := by
    have ht₁ := roundTime_le hb.1.1
    have ht₂ := roundTime_ge (i := b.1) hh'
    rw [deal_prob (hg b hb) (hB _ hb)]
    dsimp only [g]
    exact hc _ (by omega) (by omega) _ _ (Y.close _ hb.2)
  apply (shift_link (show h+n ≤ H by omega) S U r).trans
  apply (attach r f g hA hg hB h₁ h₂).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (measureReal_mono (link_mono (Set.Subset.refl _) (Set.Subset.refl _) hr)
    (measure_ne_top _ _)).trans
  let I := Fin (count δ) × Fin N
  let J := Fin (count δ) × Fin M
  rw [show count δ*N*(count δ*M) = Fintype.card (I × J) by simp [I,J]]
  apply link_cover hu hp (fun i : I => i.1.val*h) (fun j : J => j.1.val*h + 3*h)
    (fun i => X.sets i.2) (fun j => Y.sets j.2)
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨i,hi⟩ := X.cover _ ha.2
    exact ⟨(⟨_,roundTime_count hδ ht hh hn ha.1.2⟩,i),rfl,hi⟩
  · rintro _ ⟨b,hb,rfl⟩
    obtain ⟨j,hj⟩ := Y.cover _ hb.2
    exact ⟨(⟨_,roundTime_count hδ ht hh hn hb.1.2⟩,j),rfl,hj⟩
  · rintro _ ⟨b,hb,rfl⟩
    exact hB _ hb
  · exact fun i j h₁ h₂ => hb _ _ _ (Nat.sub_pos_of_lt h₁) ((Nat.sub_le _ _).trans h₂)


namespace Failure

def Savings (F : Failure α ρ) (u L : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ F.m → ∀ S U : Set ℤ, Short S F.W ∨ Short U F.W →
  ∀ v : ℝ, u ≤ v →
    (grid 1 n).real (link (block 0 n S) (block 0 n U) (-(v*F.a))) ≤ L * exp (-(F.K/2)*v)

theorem savings (hα : 0 < α) (hρ : 0 < ρ) (hu : 0 < u) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ F in large α ρ, F.Savings u L := by
  obtain ⟨δ,hδ,hδ',he⟩ := small_fraction hα (by positivity : 0 < u/4)
  let N := count (ρ*δ)
  let L := 4*(count δ*N*(count δ):ℕ)*(3*exp 2)
  have hL : 0 < L := by unfold L N count; positivity
  refine ⟨L,hL,?_⟩
  filter_upwards [connector (ρ := ρ) hδ (by positivity : 0 < u/4) (by positivity) he,
    (tendsto_t.const_mul_atTop hδ).eventually_ge_atTop 1] with F hc hh
  intro n hn S U hSU v hv
  let h := ⌈δ*F.t⌉₊
  have ht := F.t_pos
  have hl : δ*F.t ≤ h := Nat.le_ceil _
  have h' : (h:ℝ) ≤ 2*(δ*F.t) := by
    have hx : (h:ℝ) < δ*F.t+1 := Nat.ceil_lt_add_one (mul_pos hδ ht).le
    linarith
  have hd : 3*h < F.m := by
    have hδt := mul_le_mul_of_nonneg_right hδ' ht.le
    have hd' : 3*(h:ℝ) < F.t := by linarith
    unfold t at hd'
    exact_mod_cast hd'
  have hc' (i : ℕ) (hi : h ≤ i) (hi' : i ≤ 2*h) (x y : ℤ)
      (hh' : |(y:ℝ)-x| ≤ ρ*δ*F.W) :
      1/2 ≤ (clocks i).real (offer i x y (u/4*F.a)) := by
    apply hc _ (hl.trans (by exact_mod_cast hi)) _ (by omega) x y hh'
    have : (i:ℝ) ≤ 2*h := by exact_mod_cast hi'
    linarith [mul_pos hδ ht]
  have hv0 := hu.trans_le hv
  have ha := F.a_pos
  have hw : u/4*F.a+(-(v*F.a)+u/4*F.a) ≤ -(v/2*F.a) :=
    by linarith [mul_le_mul_of_nonneg_right hv ha.le]
  have hm : (0 : ℝ≥0) < F.m := by exact_mod_cast F.hm
  let p := 3*exp (2 - v/2*F.a / beta F.m)
  have hp : 0 < p := by unfold p; positivity
  have hK : F.K * (v/2) ≤ v/2*F.a / beta F.m := by
    rw [le_div_iff₀ (beta_pos _),mul_comm F.K,mul_assoc]
    exact mul_le_mul_of_nonneg_left F.beta_le (by positivity)
  have hb : 4*(count δ*N*(count δ):ℕ)*p ≤ L * exp (-(F.K/2)*v) := by
    unfold p L
    rw [mul_assoc _ (3*exp 2),mul_assoc 3 (exp 2),← exp_add]
    gcongr
    linarith
  have hk (k : ℕ) (hk : k ≤ 2*F.m) : ((k:ℝ≥0):ℝ) ≤ 2*((F.m:ℝ≥0):ℝ) := by
    push_cast
    exact_mod_cast hk
  have hn' : (n:ℝ) ≤ F.t := by unfold t; exact_mod_cast hn
  have hd' : n + 3*h ≤ 2*F.m := by omega
  have hw' : 0 < ρ*δ := mul_pos hρ hδ
  have hu' : 0 ≤ v/2*F.a := by positivity
  rcases hSU with hS|hU
  · obtain ⟨X,hX⟩ := hS.anchors F.W_pos hw'
    apply le_trans (free_block hδ ht hl hn' hd' X
      (freeAnchors U (mul_pos hw' F.W_pos).le) hc' hu' hw hp.le ?_)
    · simpa only [mul_one,N]
    intro i j k hkp hku
    obtain ⟨x,hx⟩ := hX i
    rw [hx]
    apply (offers_start hm (by exact_mod_cast hkp) (hk _ hku) x _).trans
    unfold p
    linarith [exp_pos (2 - v/2*F.a / beta F.m)]
  · obtain ⟨Y,hY⟩ := hU.anchors F.W_pos hw'
    apply le_trans (free_block hδ ht hl hn' hd'
      (freeAnchors S (mul_pos hw' F.W_pos).le) Y hc' hu' hw hp.le ?_)
    · rw [mul_one,mul_comm (count δ)]
      exact hb
    intro i j k hkp hku
    obtain ⟨y,hy⟩ := hY j
    rw [hy]
    exact offers_finish hm (by exact_mod_cast hkp) (hk _ hku) _ y

end Failure

end
end KPZ.PressureBlocks
