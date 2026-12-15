module

public import KPZ.RealMotion.Transfer

@[expose] public section

namespace KPZ.RealMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

structure Sampled (n : ℝ≥0) (ρ : Timeline) : Prop where
  sound : Sound (paths n ρ)
  agrees : ∀ a ∈ cuts n, ∀ d ∈ cuts n, -(n:ℝ) ≤ a → a < d →
    slab n ρ (a,d) = ρ (a,d)

theorem sampled (n : ℝ≥0) : ∀ᵐ ρ ∂process, Sampled n ρ := by
  have he : ∀ᵐ ρ ∂process, ∀ a ∈ cuts n, ∀ d ∈ cuts n, -(n:ℝ) ≤ a → a < d →
      slab n ρ (a,d) = ρ (a,d) :=
    (ae_ball_iff (countable_cuts n)).mpr fun _ _ =>
      (ae_ball_iff (countable_cuts n)).mpr fun _ _ =>
        ae_all_iff.mpr fun ha => ae_all_iff.mpr fun had => slab_exact ha had.le
  filter_upwards [sound_paths n,he] with ρ hρ h
  exact ⟨hρ,h⟩

private theorem double_weight {s : ℝ≥0} (hn : 1 ≤ n) (ht : 0 < t) (hs : 0 < s)
    (h : (s:ℝ) ≤ 2*t) (hr : 1 ≤ r) (hw : Comparison.Shape.weight n s x r ≤ R) :
    Comparison.Shape.weight n t x r ≤ 2*R := by
  have hn' := zero_lt_one.trans_le hn
  have hR := (hr.trans (weight_ge hn' _ _ _)).trans hw
  linarith only [weight_transfer hn' ht h hs (by norm_num) x r,hw,hR,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

/-- Simultaneous estimates on [−m,m] at scale n, using either spatial endpoint. -/
def AllPairs (q ε C p : ℝ) (m n : ℝ≥0) (r : ℝ) (ρ : Timeline) :=
  ∀ {a d : ℝ}, -(m:ℝ) ≤ a → a < d → d ≤ m →
    ∀ i o : ℤ, ∀ R : ℝ, Comparison.Shape.weight n (spanScale a d) i r ≤ R ∨
      Comparison.Shape.weight n (spanScale a d) o r ≤ R →
      Estimate q ε (duration a d) (C*R) (C*R^p*beta (spanScale a d)) i o (ρ (a,d))

def tests (m : ℝ≥0) : Set ℝ := cuts m ∩ Set.Icc (-(m:ℝ)) m

theorem Sampled.lift {m : ℝ≥0} (hρ : Sampled m ρ) (hm : Margins q ε v η M)
    (hC : 1 ≤ C) (hp : 1 ≤ p) (hn : 1 ≤ n) (hr : 1 ≤ r) (hmn : m ≤ n)
    (h : Master v η C p (tests m) n r ρ) :
    AllPairs q ε (constant C p) p m n r (slab m ρ) := by
  intro a d ha had hd i o R hR
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) hm.scale
  let u := min 1 ((d-a)/M)
  have hu : 0 < u := lt_min zero_lt_one (div_pos (sub_pos.mpr had) hM)
  have hs : M*u ≤ d-a := (le_div_iff₀' hM).mp (min_le_right _ _)
  obtain ⟨b,hb,e,he,h₁,h₂,h₃,h₄,h₅,hsame⟩ := rounded hρ.sound m i had hd hu
  have hh : (spanScale a d:ℝ) ≤ 2*spanScale b e := by
    simp only [spanScale,NNReal.coe_max,NNReal.coe_one,span had.le,span h₂.le]
    apply max_le
    · linarith only [le_max_left 1 (e-b)]
    linarith only [le_max_right 1 (e-b),h₄,hu,hs,mul_le_mul_of_nonneg_right hm.scale hu.le]
  have h₆ := hρ.agrees b hb e he (ha.trans h₁) h₂
  have h₇ : passageScore i o (ρ (b,e)) = passageScore i o (slab m ρ (a,d)) := by
    rw [← h₆]
    exact hsame o
  have h₈ : 1 ≤ R := by
    rcases hR with hR|hR <;>
      exact (hr.trans (weight_ge (zero_lt_one.trans_le hn) _ _ _)).trans hR
  apply transfer (t := duration b e) hm hC hp h₈ (NNReal.coe_pos.mpr (span_pos h₂)) hu
    (min_le_left _ _) (by rwa [span had.le]) _ _ h₇
  · have hbm := ha.trans h₁
    apply h ⟨hb,hbm,h₂.le.trans h₃⟩ ⟨he,hbm.trans h₂.le,h₃⟩
      ((neg_le_neg (show (m:ℝ) ≤ n from hmn)).trans hbm) h₂ (h₃.trans hmn)
    exact hR.imp (double_weight hn (spanScale_pos _ _) (spanScale_pos _ _) hh hr)
      (double_weight hn (spanScale_pos _ _) (spanScale_pos _ _) hh hr)
  · rwa [← NNReal.coe_le_coe,span h₂.le,span had.le]
  · rwa [span had.le,span h₂.le]

theorem Sampled.extend (hρ : Sampled n ρ) (hm : Margins q ε v η M)
    (hC : 1 ≤ C) (hp : 1 ≤ p) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (h : Master v η C p (cuts n) n r ρ) :
    Master q ε (constant C p) p Set.univ n r (slab n ρ) := by
  intro a d _ _ ha had hd
  exact hρ.lift hm hC hp hn hr le_rfl
    (fun hb he => h hb.1 he.1) ha had hd

end
end KPZ.RealMotion
