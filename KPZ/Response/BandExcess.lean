module

public import KPZ.Response.BandTrace
public import KPZ.Response.LoopChange

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

def excess (S : Set ℝ) (D : Box) (u s A L : ℝ) (R k : ℕ) : Set Input :=
  {y | ∃ a ∈ S, ∃ b ∈ S, u ≤ a ∧ a ≤ b ∧ b ≤ row u s k ∧
    ∃ x ∈ D, ∃ B ⊆ D, ∃ w, Path (read y a b B) x w ∧ 3*k+1 ≤ value A (R*L) a b w}

variable {S : Set ℝ} {D : Box} {u s A L ε b : ℝ} {R k N : ℕ} {c : ℤ}

theorem excess_depends :
    Depends (rectangle u (row u s k) D) (excess S D u s A L R k) := by
  intro y z h
  simp only [excess,Set.mem_ofPred_eq]
  refine exists_congr fun a => and_congr_right fun _ => exists_congr fun t =>
    and_congr_right fun _ => and_congr_right fun ha => and_congr_right fun _ =>
    and_congr_right fun ht => exists_congr fun x => and_congr_right fun _ =>
    exists_congr fun B => and_congr_right fun hB => ?_
  rw [local_read (y := y) (w := z) (s := a) (t := t) (B := B) fun m h₁ h₂ x hx =>
    h (show (m,x) ∈ rectangle u (row u s k) D from
      ⟨(Int.floor_mono ha).trans h₁,h₂.trans_le (Int.ceil_mono ht),hB hx⟩)]

theorem excess_bound (hS : S.Countable) (hrows : ∀ i, row u s i ∈ S)
    (hs : 0 ≤ s) (hA : 1 ≤ A) (hL : 0 < L) (hR : 1 ≤ R*L)
    (hD : ∀ x ∈ D, |(x:ℝ)-c| ≤ N*L)
    (hb : 0 ≤ b) (he : 0 ≤ ε)
    (hf : (2*((2*R+2:ℕ):ℝ)+1) * (ε*exp b + 2*exp (-b)) ≤ 1)
    (hm : ∀ i j, law.real (events (cuts S) u s A L R i j) ≤ ε) (k : ℕ) :
    law.real (excess S D u s A L R k) ≤
      ((k:ℝ)+1) * (2*N+5) * exp (-(b*k)) := by
  let I := Fin (k+1) × ↥(window (bin L c) (N+2))
  let E := fun p : I => chains (events (cuts S) u s A L R) (2*R+2) p.1 p.2 (k+1)
  have hu : excess S D u s A L R k ≤ᵐ[law] ⋃ p, E p := by
    filter_upwards [regular,mesh_ae hS] with y hy h h₀
    obtain ⟨a,ha,t,ht,h₁,h₂,h₃,x,hx,B,_,w,hp,hw⟩ := h₀
    obtain ⟨i,hi⟩ := h.trace (fun i => subset_cuts _ (hrows i)) hy hs hA hL hR
      (subset_cuts _ ha) (subset_cuts _ ht) h₁ h₂ h₃ hp
      (T := k+1) (by linarith)
    exact Set.mem_iUnion.mpr ⟨(i,⟨bin L x,bin_gap hL (hD x hx)⟩),hi⟩
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hu)).trans
    ((measureReal_iUnion_fintype_le E).trans ?_)
  have hh (p : I) : law.real (E p) ≤ exp (-(b*k)) := by
    have h := chains_bound hb he hf (events_increasing _ _ _ _ _ _) hm p.1 p.2 (k+1)
    rwa [show b*(1-((k:ℝ)+1)) = -(b*k) by ring] at h
  refine (Finset.sum_le_sum fun p _ => hh p).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,I,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe,window_card,nsmul_eq_mul]
  push_cast
  ring

end Band

end Coordinates

end Response

end
end KPZ
