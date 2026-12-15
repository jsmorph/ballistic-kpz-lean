module

public import KPZ.Matching.Chance

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open ShortRows

namespace Bounds

variable {μ : Modulus} {ξ ξ' w₀ : ℝ} {d ℓ : ℕ} {S : Set ℝ} {w : Window}

def B (μ : Modulus) := 4*μ.C 1+2
def Q (μ : Modulus) := 500*μ.C (500*μ.C (B μ))
def D (μ : Modulus) := μ.C (Q μ)+1
def K (μ : Modulus) := D μ+2
def H (μ : Modulus) := 500*μ.C (K μ)
def δ (μ : Modulus) (ξ : ℝ) := μ.δ (Q μ) (ξ/1000)
def ratio (d : ℕ) := ((2:ℝ)^d)⁻¹

theorem ratio_pos (d : ℕ) : 0 < ratio d := by unfold ratio; positivity

theorem B_ge (μ : Modulus) : 3 ≤ B μ := by
  unfold B
  linarith only [μ.large le_rfl]

theorem B_Q (μ : Modulus) : B μ ≤ Q μ := by
  have hb := B_ge μ
  have hh := μ.large (show 1 ≤ B μ by linarith only [hb])
  unfold Q
  linarith only [hb,hh,μ.large (show 1 ≤ 500*μ.C (B μ) by linarith only [hb,hh])]

theorem Q_one (μ : Modulus) : 1 ≤ Q μ := by linarith only [B_ge μ,B_Q μ]

theorem B_D (μ : Modulus) : B μ ≤ D μ := by
  unfold D
  linarith only [B_Q μ,μ.large (Q_one μ)]

theorem D_one (μ : Modulus) : 1 ≤ D μ := by linarith only [B_ge μ,B_D μ]

theorem K_one (μ : Modulus) : 1 ≤ K μ := by unfold K; linarith only [D_one μ]

theorem B_H (μ : Modulus) : B μ-1+1 ≤ H μ := by
  have hb := μ.large (K_one μ)
  unfold H
  unfold K at hb ⊢
  linarith only [hb,B_D μ,D_one μ]

theorem δ_range (μ : Modulus) (hx : 0 < ξ) (hx' : ξ ≤ 1) :
    0 < δ μ ξ ∧ δ μ ξ ≤ 1 := by
  have he : 0 < ξ/1000 := by positivity
  have he' : ξ/1000 ≤ 1 := by linarith only [hx']
  unfold δ
  exact ⟨μ.positive (Q_one μ) he he',by linarith only [μ.small (Q_one μ) he he']⟩

structure Small (μ : Modulus) (ξ ξ' w₀ : ℝ) where
  t : ℝ
  s : ℝ
  e : ℝ
  ξ_pos : 0 < ξ'
  ξ_le : ξ' ≤ ξ
  ξ_small : ξ ≤ 1
  gate_pos : 0 < w₀
  gate_small : w₀ ≤ 1/4
  pos : 0 < e
  fine : e ≤ s
  short : s ≤ t
  near : 1000*t ≤ ξ'
  close : 1000*t ≤ w₀
  gap : 20*e ≤ δ μ ξ
  gateway : 8*w₀ ≤ δ μ ξ
  transfer : 16*s ≤ δ μ ξ
  move : 16*s ≤ μ.δ (Q μ) t
  motion : 4*e ≤ μ.δ (Q μ) s
  smooth : 4*e ≤ μ.δ 1 s

theorem small (μ : Modulus) (hx : 0 < ξ) (hx' : ξ ≤ 1) :
    ∃ w₀, 0 < w₀ ∧ w₀ < 1/4 ∧
      ∀ ξ', 0 < ξ' → ξ' ≤ ξ → Nonempty (Small μ ξ ξ' w₀) := by
  obtain ⟨hd,hd'⟩ := δ_range μ hx hx'
  let w₀ := δ μ ξ/8
  have hw : 0 < w₀ := by unfold w₀; positivity
  have hw' : w₀ < 1/4 := by unfold w₀; linarith only [hd']
  refine ⟨w₀,hw,hw',fun ξ' hξ hξ' => ?_⟩
  let t := min ξ' w₀/1000
  have ht : 0 < t := by unfold t; positivity
  have ht₁ : 1000*t ≤ ξ' := by unfold t; linarith only [min_le_left ξ' w₀]
  have ht₂ : 1000*t ≤ w₀ := by unfold t; linarith only [min_le_right ξ' w₀]
  have ht₃ : t ≤ 1 := by linarith only [ht₁,hξ',hx']
  have ht₄ := μ.positive (Q_one μ) ht ht₃
  let y := min (δ μ ξ) (μ.δ (Q μ) t)
  have hy : 0 < y := lt_min hd ht₄
  let s := min t (y/20)
  have hs : 0 < s := lt_min ht (by positivity)
  have hs₁ : s ≤ t := min_le_left _ _
  have hs₂ : 20*s ≤ y := by unfold s; linarith only [min_le_right t (y/20)]
  have hs₃ := μ.positive (Q_one μ) hs (hs₁.trans ht₃)
  have hs₄ := μ.positive le_rfl hs (hs₁.trans ht₃)
  let z := min (μ.δ (Q μ) s) (μ.δ 1 s)
  have hz : 0 < z := lt_min hs₃ hs₄
  let e := min s (z/4)
  have he : 0 < e := lt_min hs (by positivity)
  have he₁ : e ≤ s := min_le_left _ _
  have he₂ : 4*e ≤ z := by unfold e; linarith only [min_le_right s (z/4)]
  have h₁ : y ≤ δ μ ξ := min_le_left _ _
  have h₂ : y ≤ μ.δ (Q μ) t := min_le_right _ _
  refine ⟨⟨t,s,e,hξ,hξ',hx',hw,hw'.le,he,he₁,hs₁,ht₁,ht₂,?_,?_,?_,?_,?_,?_⟩⟩
  · linarith only [he₁,hs₂,h₁]
  · unfold w₀
    linarith only
  · linarith only [hs₂,h₁,hs]
  · linarith only [hs₂,h₂,hs]
  · exact he₂.trans (min_le_left _ _)
  · exact he₂.trans (min_le_right _ _)

end Bounds

end
end KPZ.Matching
