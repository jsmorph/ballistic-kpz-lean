module

public import KPZ.Response.LateItinerary

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Late

open Exposure Meeting

variable {n : ℕ} {v : Fin (n+1) → ℝ≥0} {a b N : ℝ≥0} {A : ℝ}

def High (N : ℝ≥0) (A : ℝ) (ξ : Timeline) (w : List Move) :=
  (seed 0 (ξ (0,N)):ℝ) ≤ score w + A

theorem position (hb : b ≤ N) :
    ∀ᵐ ξ ∂process, ∀ B w u, Path (ξ (0,N) B) 0 (w++u) → Path (ξ (0,b) B) 0 w →
      High N A ξ (w++u) → Eligible b N A (endpoint 0 w) ξ := by
  filter_upwards [concat b.coe_nonneg (NNReal.coe_le_coe.mpr hb),cut_depth 0 b,cut_depth b N]
    with ξ hj hd hf B w u hw hp hs
  rw [hj] at hw
  change Path (ξ (0,b) B ++ ξ (b,N) B) _ _ at hw
  obtain ⟨p,q,hpq,hp',hq⟩ := hw.split
  obtain ⟨rfl,rfl⟩ := matching_prefix hp hp' hpq
  obtain ⟨k,hk,hk'⟩ := score_above ((Reversal.score_threshold (hd 0)
    (y := endpoint 0 w)).mpr ⟨B,w,hp,rfl,le_rfl⟩)
  have hu := hq.le_best.trans ((hf _).le_seed B)
  refine ⟨k,hk,hs.trans ?_⟩
  rw [score_append,Nat.cast_add]
  gcongr

theorem positions (hv : StrictMono v) (ha : v 0 = 0) (hN : v (Fin.last n) = N) :
    ∀ᵐ ξ ∂process, ∀ B W, Follows 0 W (pieces v B ξ) → High N A ξ (joined W) →
      ∀ i : Fin n, Eligible (v i.castSucc) N A (site 0 W i) ξ := by
  have hs (i : Fin n) :=
    position (A := A) (show v i.castSucc ≤ N by rw [← hN]; exact hv.monotone (Fin.le_last _))
  filter_upwards [pieces_joined hv ha hN,ae_all_iff.mpr (initial_pieces hv),
    ae_all_iff.mpr hs] with ξ hj hp h B W hw he i
  let u := ((List.ofFn W).drop i.val).flatten
  have hu : Meeting.initial W i.castSucc ++ u = joined W := by
    unfold Meeting.initial u
    rw [Fin.val_castSucc,← List.flatten_append,List.take_append_drop]
    rfl
  have h₁ := initial_path hw i.castSucc
  rw [hp,ha,NNReal.coe_zero] at h₁
  rw [NNReal.coe_zero] at hj
  exact h i B (Meeting.initial W i.castSucc) u (by rw [hu,← hj]; exact hw.path) h₁ (by rwa [hu])

theorem score_floor (ha : a ≤ N) (t : ℝ≥0) (n : ℕ) (E : ℝ) :
    ∀ᵐ ξ ∂process, Scores a N A E ξ → Scores (a+n*t) N A E ξ →
      ∀ B W, Follows 0 W (pieces (times a N t n) B ξ) → High N A ξ (joined W) →
      (∀ i, Eligible (times a N t n i.castSucc) N A (site 0 W i) ξ) →
        speed*(n*t:ℝ) - (2*E+A) ≤ score (joined (center W)) := by
  filter_upwards [seed_extend a.coe_nonneg (NNReal.coe_le_coe.mpr ha),cut_depth 0 a,
    cut_depth (↑(a+n*t:ℝ≥0)) N] with ξ he hd hf h₁ h₂ B W hw hH hs
  have hp := hw 0
  rw [front,site_zero] at hp
  obtain ⟨k,hk,hk'⟩ := score_above ((Reversal.score_threshold (hd 0)
    (y := endpoint 0 (W 0))).mpr ⟨B,W 0,hp,rfl,le_rfl⟩)
  have h₃ : (score (W 0):ℝ) + seed (endpoint 0 (W 0)) (ξ (a,N)) ≤ seed 0 (ξ (0,N)) := by
    exact_mod_cast (Nat.add_le_add_right hk' _).trans (he 0 _ _ hk)
  let i : Fin (n+2) := (0 : Fin (n+1)).succ
  let j := Fin.last (n+1)
  have h₄ : Eligible a N A (endpoint 0 (W 0)) ξ := by
    have h := hs i
    unfold i at h
    rw [middle,Fin.val_zero,Nat.cast_zero,zero_mul,add_zero,site_succ,site_zero] at h
    exact h
  have h₅ : Eligible (a+n*t) N A (site 0 W j) ξ := by
    simpa only [j,last] using hs (Fin.last (n+1))
  have ht := hw j
  rw [show pieces (times a N t n) B ξ j = _ from back B ξ a N t n] at ht
  have h₆ : (score (W j):ℝ) ≤ seed (site 0 W j) (ξ (↑(a+n*t),N)) :=
    Nat.cast_le.mpr (ht.le_best.trans ((hf _).le_seed B))
  have h₇ := (abs_le.mp (h₁ _ h₄).2).1
  have h₈ := (abs_le.mp (h₂ _ h₅).2).2
  rw [High,joined_center,score_append,score_append,Nat.cast_add,Nat.cast_add] at hH
  change _ ≤ _ + (score (W j):ℝ) + A at hH
  rw [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast] at h₆ h₈
  linarith only [h₃,h₆,h₇,h₈,hH]

end Late

end Response

end
end KPZ
