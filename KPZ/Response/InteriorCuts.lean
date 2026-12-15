module

public import KPZ.Response.ChosenEndpoints

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Meeting

open Exposure

variable {n : ℕ} {v : Fin (n+1) → ℝ≥0} {a b N : ℝ≥0} {A : ℝ}

def pieces (v : Fin (n+1) → ℝ≥0) (B : Box) (ξ : Timeline) : Sequence n :=
  fun i => ξ (v i.castSucc,v i.succ) B

def spans (v : Fin (n+1) → ℝ≥0) : Fin n → ℝ≥0 := fun i => v i.succ - v i.castSucc

theorem pieces_law (hv : StrictMono v) (B : Box) :
    MeasurePreserving (pieces v B) process (panelLaw B (spans v)) := by
  have hh : StrictMono (fun i => (v i:ℝ)) := fun _ _ h => hv h
  have he (i : Fin n) :
      Intervals.duration (v i.castSucc) (v i.succ) = spans v i := by
    rw [Intervals.duration,spans,← NNReal.coe_sub (hv Fin.castSucc_lt_succ).le,
      Real.toNNReal_coe]
  have ht := partition_law hh
  simp only [he] at ht
  exact (measurePreserving_pi _ _ fun i => clocks_in (spans v i) B).comp ht

private def initial {α : Type*} (W : Fin n → List α) (i : Fin (n+1)) :=
  ((List.ofFn W).take i.val).flatten

private theorem initial_succ {α : Type*} (W : Fin n → List α) (i : Fin n) :
    initial W i.succ = initial W i.castSucc ++ W i := by
  have h : i.val < (List.ofFn W).length := by simp
  rw [initial,Fin.val_succ,List.take_succ_eq_append_getElem h,List.flatten_append,
    List.flatten_singleton,List.getElem_ofFn]
  rfl

private theorem initial_path {R : Sequence n} {x : ℤ} {W : Itinerary n}
    (h : Follows x W R) (i : Fin (n+1)) : Path (initial R i) x (initial W i) := by
  induction i using Fin.induction with
  | zero => exact .nil _
  | succ i ih =>
    rw [initial_succ,initial_succ]
    exact ih.append (h i)

private theorem initial_pieces (hv : StrictMono v) (i : Fin (n+1)) :
    ∀ᵐ ξ ∂process, ∀ B, initial (pieces v B ξ) i = ξ (v 0,v i) B := by
  induction i using Fin.induction with
  | zero =>
    filter_upwards [inactive (le_refl (v 0:ℝ))] with ξ h B
    rw [h]
    rfl
  | succ i ih =>
    have ha : (v 0:ℝ) ≤ v i.castSucc := hv.monotone (Fin.zero_le _)
    have hb : (v i.castSucc:ℝ) ≤ v i.succ := (hv Fin.castSucc_lt_succ).le
    filter_upwards [ih,concat ha hb] with ξ h he B
    rw [initial_succ,h,he]
    rfl

theorem pieces_joined (hv : StrictMono v) (ha : v 0 = a) (hN : v (Fin.last n) = N) :
    ∀ᵐ ξ ∂process, ∀ B, joined (pieces v B ξ) = ξ (a,N) B := by
  filter_upwards [initial_pieces hv (Fin.last n)] with ξ hh B
  specialize hh B
  rw [initial,Fin.val_last,List.take_of_length_le (by simp),ha,hN] at hh
  exact hh

private theorem path_site (hab : a ≤ b) (hb : b ≤ N) :
    ∀ᵐ ξ ∂process, ∀ B x w u, Eligible a N A x ξ →
      Path (ξ (a,N) B) x (w++u) → Path (ξ (a,b) B) x w →
      score (w++u) = seed x (ξ (a,N)) → Eligible b N A (endpoint x w) ξ := by
  have h : (a:ℝ) ≤ b := hab
  filter_upwards [concat h (show (b:ℝ) ≤ N from hb),cut_join a.coe_nonneg h,
    cut_depth a b,cut_depth b N] with ξ hj he hd hf B x w u hx hw hp hs
  rw [hj] at hw
  change Path (ξ (a,b) B ++ ξ (b,N) B) _ _ at hw
  obtain ⟨p,q,hpq,hp',hq⟩ := hw.split
  obtain ⟨rfl,rfl⟩ := matching_prefix hp hp' hpq
  obtain ⟨k,hk,hk'⟩ := hx
  obtain ⟨l,hl,hl'⟩ := score_above ((Reversal.score_threshold (hd x)
    (y := endpoint x w)).mpr ⟨B,w,hp,rfl,le_rfl⟩)
  obtain ⟨m,hm,hm'⟩ := he _ _ _ _ _ hk hl
  have hu := hq.le_best.trans ((hf _).le_seed B)
  rw [score_append] at hs
  have hs' : k + seed x (ξ (a,N)) ≤ m + seed (endpoint x w) (ξ (b,N)) := by omega
  exact ⟨m,hm,hk'.trans (add_le_add_left (by exact_mod_cast hs') _)⟩

theorem sites_eligible (hv : StrictMono v) (ha : v 0 = a) (hN : v (Fin.last n) = N) :
    ∀ᵐ ξ ∂process, ∀ B x W, Eligible a N A x ξ → Follows x W (pieces v B ξ) →
      score (joined W) = seed x (ξ (a,N)) →
      ∀ i : Fin n, Eligible (v i.castSucc) N A (site x W i) ξ := by
  have hs (i : Fin n) :=
    path_site (A := A) (show a ≤ v i.castSucc by rw [← ha]; exact hv.monotone (Fin.zero_le _))
      (show v i.castSucc ≤ N by rw [← hN]; exact hv.monotone (Fin.le_last _))
  filter_upwards [pieces_joined hv ha hN,ae_all_iff.mpr (initial_pieces hv),
    ae_all_iff.mpr hs] with ξ hj hp h B x W hx hw he i
  let u := ((List.ofFn W).drop i.val).flatten
  have hu : initial W i.castSucc ++ u = joined W := by
    unfold initial u
    rw [Fin.val_castSucc,← List.flatten_append,List.take_append_drop]
    rfl
  have h₁ := initial_path hw i.castSucc
  rw [hp,ha] at h₁
  exact h i B x (initial W i.castSucc) u hx (by rw [hu,← hj]; exact hw.path) h₁ (by rwa [hu])

end Meeting

end Response

end
end KPZ
