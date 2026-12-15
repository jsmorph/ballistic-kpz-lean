module

public import KPZ.Encounter.Ends
public import KPZ.Matching.Depth
public import KPZ.Response.HorizonTheorem

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry Matching

namespace OriginalPath

variable {N : ℝ≥0} {T : Scale} {A : World N} {L a b g l : ℝ}
  {i j x : ℤ} {p : List Move} {m : Bool}

namespace Setup

variable (h : Setup T A L)

include h

theorem close_path (M : Middle T A.y) (m : Bool)
    (hu : ↑((A.J m).free (KPZ.join (Coordinates.cuts N (A.c,A.y)))-5*L) ≤
      A.arrival T m A.y M.x + ↑((score M.p:ℝ)+M.k+score M.q+A.departure T A.y M.stop)) :
    NearZero T.r T.w₀ M.x ∧ NearZero T.r T.w₀ M.stop ∧
      Boxed T.r T.D M.x M.p ∧ Boxed T.r T.D M.a M.q := by
  have hn := (WithBot.add_ne_bot.mp ((WithBot.bot_lt_coe _).trans_le hu).ne').1
  apply h.confined_middle M (World.front_at h.sampled hn) (World.back_at h.sampled M.stop)
  rw [World.frontCost_eq hn,← WithBot.coe_add,WithBot.coe_le_coe] at hu
  unfold Middle.gain earned World.backCost World.last
  unfold World.first World.level Geometry.value at hu
  linarith only [hu]

theorem confined {w : Window} (hw : Covers T w) (hc : WellCut N w (A.c,A.y))
    (hf : Coordinates.fits N w.height A.c) (m : Bool) :
    (A.J m).Confined (frame N w.height (A.c,A.y)) A.c.1 w.gate w.width L := by
  intro i p j q k hp hq hk hu
  obtain ⟨x,rfl⟩ : ∃ x, i = x+A.c.1 := ⟨i-A.c.1,by omega⟩
  obtain ⟨a,rfl⟩ : ∃ a, j = a+A.c.1 := ⟨j-A.c.1,by omega⟩
  have he : Allowed 0 (endpoint x p) a k := by
    simpa only [endpoint_shift,add_neg_cancel,add_neg_cancel_right]
      using hk.translate (-A.c.1)
  simp only [frame,hw.height,field_segment,add_sub_cancel_right] at hp hq
  let M : Middle T A.y := ⟨x,a,p,q,k,hp,hq,he⟩
  rw [(hc hf).2,Prizes.optionPath,endpoint_shift] at hu
  simp only [frame,hw.height] at hu
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.close_path M m hu
  rw [endpoint_shift]
  exact ⟨hw.at_gate.mpr (by rw [add_sub_cancel_right]; exact h₁),
    hw.at_gate.mpr (by rw [add_sub_cancel_right]; exact h₂),
    hw.inside (by rw [add_sub_cancel_right]; exact h₃),
    hw.inside (by rw [add_sub_cancel_right]; exact h₄)⟩

theorem within {w : Window} (hw : Covers T w) (hc : WellCut N w (A.c,A.y)) :
    Within A.e N L w (A.c,A.y) := by
  have hf : Coordinates.fits N w.height A.c := by
    unfold Coordinates.fits
    rw [hw.height]
    have hu : -A.c.2 ≤ -8*(T.r:ℝ) := h.room.left
    exact ⟨by linarith only [hu,T.gate_le,T.real_pos],
      le_trans (by linarith only [T.gate_le,T.real_pos]) h.room.right⟩
  exact ⟨hf,h.confined hw hc hf false,h.confined hw hc hf true⟩

end Setup

end OriginalPath

open Matching.Bounds

/-- One-system confinement before replacing the rows. -/
theorem within {μ : Modulus} {ξ ξ' w₀ : ℝ} {A : Small μ ξ ξ' w₀}
    {S : Set ℝ} {w : Window} {d ℓ : ℕ} {e : Experiment} {n N : ℝ≥0}
    {ρ L : ℝ} {q : Sample}
    (h : Level A S w d ℓ) (hb : Bulk e n N ρ (ratio d) L q)
    (hl : 5*L ≤ ratio d * beta (2^ℓ))
    (hR : Shell.AtRadius μ (Band.cuts S) q.2 N (2^ℓ) (K μ) (ratio d))
    (hs : Annulus.Sampled (horizons (Band.cuts S) q.1 N) q.2)
    (hc : WellCut N w q) (ha : 8*((2:ℝ≥0)^ℓ:ℝ) ≤ q.1.2)
    (hz : 8*((2:ℝ≥0)^ℓ:ℝ) ≤ N-q.1.2) (hn : n^(1-ρ/2) ≤ 2^ℓ) : Within e N L w q := by
  let T := h.spec
  let V : World N := ⟨q.1,e,q.2,0⟩
  obtain ⟨⟨U,W,_⟩,hg⟩ := hb.geometry hs (horizons_start _ _ _)
    (horizons_subset _ _ _ T.zero) (horizons_stop _ _ _)
  have hm : spatialWidth (n^(1-ρ/2)) ≤ T.W := by
    rcases eq_or_ne (n^(1-ρ/2)) 0 with hh|hh
    · rw [hh]
      exact (spatialWidth_le 0).trans T.W_pos.le
    · exact spatialWidth_mono (pos_of_ne_zero hh) hn
  have ht : OriginalPath.Setup T V L := by
    refine ⟨hs,⟨?_,hz⟩,h.fine,hl,hR.bounded,?_,fun m => (hg (V.prize m)).1,
      fun m => hR.from_maximal ha hz hs (hg (V.prize m)).1,?_⟩
    · change -q.1.2 ≤ -8*((2:ℝ≥0)^ℓ:ℝ)
      linarith only [ha]
    · rintro (_|_)
      · exact ⟨U⟩
      · exact ⟨W⟩
    · intro m x y k hk hu
      have hh := mul_le_mul_of_nonneg_left hm (ratio_pos d).le
      obtain ⟨hx,hy⟩ := (hg (V.prize m)).2 x y k hk hu
      exact ⟨hx.trans hh,hy.trans hh⟩
  exact ht.within h.dyadic.toCovers hc

end
end KPZ.Encounter
