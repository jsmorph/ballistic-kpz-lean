module

public import KPZ.ObservedPaths.Paths
public import KPZ.ObservedPaths.Comparison

@[expose] public section

namespace KPZ.ObservedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Response Response.Exposure Response.Meeting

variable {x y z i j k : ℤ} {a b : Move} {w u p q : List Move} {r s : History}
  {B : Box} {ω : Slice} {t N : ℝ≥0} {ξ : Timeline} {n : ℕ}

open BoxBounds (clocksAt)
open RealMotion (Sound)

variable {J : Prices} {d : ℝ}

structure Grid (N : ℝ≥0) (F G : Finset (Cut N)) where
  n : ℕ
  v : Fin (n+1) → ℝ≥0
  mono : StrictMono v
  zero : v 0 = 0
  last : v (Fin.last n) = N
  f : F → Fin (n+1)
  g : G → Fin (n+1)
  observed : ∀ i, v (f i) = i.val.val
  tested : ∀ i, v (g i) = i.val.val

theorem grid (F G : Finset (Cut N)) : Nonempty (Grid N F G) := by
  classical
  let U := insert 0 (insert N ((F ∪ G).image Subtype.val))
  have h₀ : 0 ∈ U := by simp [U]
  have hN : N ∈ U := by simp [U]
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr
    (show U.Nonempty from ⟨0,h₀⟩))
  let v := U.orderEmbOfFin hn
  have hf : ∀ i : F, ∃ j, v j = i.val.val := by
    intro i
    change i.val.val ∈ Set.range v
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_union_left G i.property)))
  have hg : ∀ i : G, ∃ j, v j = i.val.val := by
    intro i
    change i.val.val ∈ Set.range v
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_union_right F i.property)))
  choose f hf using hf
  choose g hg using hg
  refine ⟨n,v,v.strictMono,?_,?_,f,g,hf,hg⟩
  · obtain ⟨i,hi⟩ : 0 ∈ Set.range v := by rwa [Finset.range_orderEmbOfFin]
    exact le_antisymm ((v.monotone (Fin.zero_le i)).trans hi.le) zero_le
  obtain ⟨i,hi⟩ : N ∈ Set.range v := by rwa [Finset.range_orderEmbOfFin]
  apply le_antisymm _ (hi.ge.trans (v.monotone (Fin.le_last _)))
  have h := U.orderEmbOfFin_mem hn (Fin.last n)
  change v (Fin.last n) ∈ U at h
  simp only [U,Finset.mem_insert,Finset.mem_image] at h
  rcases h with he|he|⟨t,_,he⟩
  · exact he.le.trans zero_le
  · exact he.le
  exact he.ge.trans t.property

variable {G F : Finset (Cut N)} {L : (G → ℤ) → ℕ → Prop}

namespace Grid

structure Exact (g : Grid N F G) (ξ : Timeline) : Prop extends Sound (clocksAt ξ) where
  reads : ∀ i B, initial (pieces g.v B ξ) i = clocksAt ξ (g.v i) B

theorem exact_ae (g : Grid N F G) : ∀ᵐ ξ ∂process, g.Exact ξ := by
  filter_upwards [RealMotion.sound,ae_all_iff.mpr (initial_pieces g.mono),
    ae_all_iff.mpr (fun i => ClockPath.exact_history (g.v i))] with ξ hs he hh
  refine ⟨hs,fun i B => ?_⟩
  rw [he i B,g.zero,NNReal.coe_zero]
  exact congrFun (hh i).symm B

variable {g : Grid N F G}

theorem Exact.whole (h : g.Exact ξ) (B : Box) :
    joined (pieces g.v B ξ) = clocksAt ξ N B := by
  simpa only [initial_last,g.last] using h.reads (Fin.last _) B

theorem initial_prefix (W : Itinerary n) (i : Fin (n+1)) :
    ∃ u, joined W = initial W i ++ u := by
  refine ⟨((List.ofFn W).drop i.val).flatten,?_⟩
  rw [Meeting.initial,← List.flatten_append,List.take_append_drop]
  rfl

theorem Exact.before (h : g.Exact ξ) {W : Itinerary g.n}
    (hW : Follows x W (pieces g.v B ξ)) (hi : inside B x (joined W)) (i : Fin (g.n+1)) :
    Before x (joined W) (clocksAt ξ (g.v i)) (initial W i) := by
  refine ⟨initial_prefix W i,?_⟩
  obtain ⟨u,hu⟩ := initial_prefix W i
  rw [hu] at hi
  exact hi.append.1.segment (h.consistent _) (by rw [← h.reads]; exact initial_path hW i)

end Grid

end
end KPZ.ObservedPaths
