module

public import KPZ.ClockPath.Basic
import KPZ.Response.FineClocks

@[expose] public section

namespace KPZ.ClockPath

open Intervals MeasureTheory Filter Topology Response.Coordinates

private theorem contains {m : ℤ} {t : ℝ} (hl : (m:ℝ) < t) (hr : t ≤ (m:ℝ)+1) (n : ℕ) :
    ∃ j, (bin m n j).1 < t ∧ t ≤ (bin m n j).2 := by
  have aux (k : ℕ) (hk : t ≤ date m n k) :
      ∃ i < k, date m n i < t ∧ t ≤ date m n (i+1) := by
    induction k with
    | zero => simp only [date_start] at hk; exact (hl.not_ge hk).elim
    | succ k ih =>
      rcases lt_or_ge (date m n k) t with h|h
      · exact ⟨k,k.lt_succ_self,h,hk⟩
      · obtain ⟨i,hi,he⟩ := ih h
        exact ⟨i,hi.trans k.lt_succ_self,he⟩
  obtain ⟨i,hi,he⟩ := aux (2^n) (by rwa [date_end])
  exact ⟨⟨i,hi⟩,he⟩

theorem simple_ae (w : ℝ → Timeline → Slice) (he : ∀ t, ∀ᵐ ξ ∂process, w t ξ = ξ (0,t))
    (hr : ∀ᵐ ξ ∂process, Regular (fun t => w t ξ)) :
    ∀ᵐ ξ ∂process, Simple (fun t => w t ξ) := by
  have h (m : ℤ) (hm : 0 ≤ m) (n : ℕ) (j : Fin (2^n)) :
      ∀ᵐ ξ ∂process, w (bin m n j).2 ξ = join (w (bin m n j).1 ξ,ξ (bin m n j)) := by
    have hd : 0 ≤ (bin m n j).1 := by
      have hh := (date_mono m n).monotone (Nat.zero_le j.val)
      rw [date_start] at hh
      exact (Int.cast_nonneg hm).trans hh
    filter_upwards [he (bin m n j).1,he (bin m n j).2,concat hd (bins_positive n (m,j)).le]
      with ξ hl hr hc
    rw [hl,hr,hc]
  filter_upwards [hr,ae_all_iff.mpr fun m => ae_all_iff.mpr fun hm =>
    ae_all_iff.mpr fun n => ae_all_iff.mpr (h m hm n),
    ae_all_iff.mpr fun m => ae_all_iff.mpr (fine m)] with ξ hw hc hf t B
  rcases le_or_gt t 0 with ht|ht
  · exact Eventually.of_forall fun u => by simp [hw.zero t ht,empty]
  let m := ⌈t⌉-1
  have hm : 0 ≤ m := sub_nonneg.mpr (Int.ceil_pos.mpr ht)
  obtain ⟨n,hn⟩ := (hf m B).exists
  obtain ⟨j,hl,hr⟩ := contains (m := m) (t := t)
    (by simpa [m,sub_lt_iff_lt_add] using Int.ceil_lt_add_one t)
    (by simpa [m] using Int.le_ceil t) n
  filter_upwards [(eventually_gt_nhds hl).filter_mono nhdsWithin_le_nhds] with u hu
  refine (hw.prefix hr B).length_le.trans ?_
  rw [hc m hm n j,join,List.length_append]
  exact Nat.add_le_add (hw.prefix hu.le B).length_le (hn j)

end KPZ.ClockPath
