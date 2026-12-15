module

public import KPZ.Response.BandStep

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

variable {S : Set ℝ} {u s A L a b T : ℝ} {x : ℤ} {R k n i : ℕ}
    {w : List Move} {y z : Input} {B : Box}

/-- A read at a later time is preserved by a split at the current cut. -/
def Later (a : ℝ) (y z : Input) := ∀ t v, a ≤ t → read z t v = read y t v

private theorem Mesh.chain_of_path (h : Mesh S y) (hrows : ∀ i, row u s i ∈ S)
    (hs : 0 ≤ s) (hA : 1 ≤ A) (hL : 0 < L) (hR : 1 ≤ R*L)
    (hb : b ∈ S) (hb' : b ≤ row u s k) (ha : a ∈ S)
    (h₁ : row u s i ≤ a) (h₂ : a ≤ row u s (i+1)) (hab : a ≤ b) (hi : i ≤ k)
    (hp : Path (read y a b B) x w) (hn : w.length + k < n+i)
    (hT : T + 2*((k:ℝ)-i) ≤ value A (R*L) a b w)
    (hz : Regular z) (he : Later a y z) :
    z ∈ chain (events S u s A L R) (2*R+2) n i (bin L x) T := by
  induction n generalizing i x w a T z with
  | zero => omega
  | succ n ih =>
    rcases h.divide hA hR ha hb (hrows _) hab h₂ hp with ht|
      ⟨d,hd,hda,hu,hdb,r,q,rfl,hr,hq,ht,ht',hf⟩
    · exact chain_stop (by linarith [show (i:ℝ) ≤ k by exact_mod_cast hi])
    have hA' := zero_lt_one.trans_le hA
    have hR' := zero_lt_one.trans_le hR
    have hv := hT.trans (value_append hA' hR' a d b r q)
    rw [List.length_append] at hn
    have he' : Later d y z := fun t v hdt => he t v (hda.trans hdt)
    apply chain_step (bin_step hL x ht')
    rw [add_sub_cancel]
    rcases hf with ⟨rfl,hfb⟩|⟨hlt,hr',hg⟩
    · have hk : i+1 ≤ k := by
        by_contra! hk
        exact (hfb.trans_le hb').not_ge (row_mono u hs hk.le)
      refine Or.inr (Or.inr (ih hd le_rfl (row_mono u hs (i+1).le_succ) hdb hk hq
        (by omega) ?_ hz he'))
      push_cast
      linarith
    · have hn' : q.length + k < n+i := by omega
      by_cases ht₀ : earned a d r ≤ -6*A
      · have hv' := value_neg hA' hR' ht' ht₀
        exact Or.inr (Or.inl (ih hd (h₁.trans hda) hu hdb hi hq hn' (by linarith) hz he'))
      obtain ⟨p,j,hp',hj,hpj,hl,hh⟩ := Rings.split_time hz d
      have hf : Later d y j := fun t v hdt => (hh t v hdt).trans (he' t v hdt)
      refine Or.inl ⟨(p,j),⟨?_,ih hd (h₁.trans hda) hu hdb hi hq hn' (by linarith) hj hf⟩,
        hp',hj,hpj.le⟩
      refine ⟨a,ha,d,hd,h₁,hlt,hu,x,B,r,rfl,?_,hg,lt_of_not_ge ht₀⟩
      rw [hl a d le_rfl,he a d le_rfl]
      exact hr

theorem start_row (hs : 0 ≤ s) (ha : u ≤ a) (ht : a ≤ row u s k) :
    ∃ i : Fin (k+1), row u s i ≤ a ∧ a ≤ row u s (i.val+1) := by
  let P := fun i => row u s i ≤ a
  have hp : P 0 := by simpa [P,row]
  let i := Nat.findGreatest P k
  have hi : i ≤ k := Nat.findGreatest_le _
  refine ⟨⟨i,Nat.lt_succ_of_le hi⟩,Nat.findGreatest_spec (Nat.zero_le k) hp,?_⟩
  change a ≤ row u s (i+1)
  rcases hi.eq_or_lt with hik|h
  · rw [hik]
    exact ht.trans (row_mono u hs k.le_succ)
  · exact le_of_not_gt fun he =>
      (Nat.not_succ_le_self i) (Nat.le_findGreatest (P := P) h he.le)

theorem Mesh.trace (h : Mesh S y) (hrows : ∀ i, row u s i ∈ S) (hy : Regular y)
    (hs : 0 ≤ s) (hA : 1 ≤ A) (hL : 0 < L) (hR : 1 ≤ R*L)
    (ha : a ∈ S) (hb : b ∈ S) (hu : u ≤ a) (hab : a ≤ b) (ht : b ≤ row u s k)
    (hp : Path (read y a b B) x w) (hT : T + 2*k ≤ value A (R*L) a b w) :
    ∃ i : Fin (k+1),
      y ∈ chains (events S u s A L R) (2*R+2) i (bin L x) T := by
  obtain ⟨i,hi,hi'⟩ := start_row hs hu (hab.trans ht)
  refine ⟨i,Set.mem_iUnion.mpr ⟨w.length+k+1,h.chain_of_path hrows hs hA hL hR
    hb ht ha hi hi' hab (Nat.le_of_lt_succ i.isLt) hp (by omega) ?_ hy (fun _ _ _ => rfl)⟩⟩
  exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) i.val]) hT

end Band

end Coordinates

end Response

end
end KPZ
