module

public import KPZ.Sharp.Marks

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Junction Hull Panels Lower

structure Schedule (g : Grid) (c : Setup) (X : ℤ → ℤ) (J P h : ℕ) (ω : Inputs)
    (M : ℕ → Marked) (I : ℕ → ℤ) : Prop where
  gap : 4*J+100 ≤ h
  atMark : ∀ t, AtMark g c X J P (t*h) ω (M t) (I t)

variable {g : Grid} {c : Setup} {ω : Inputs} {X : ℤ → ℤ}
  {J P h t u W N : ℕ} {M : ℕ → Marked} {I : ℕ → ℤ} {S : Finset ℕ}

theorem schedule_exists (hs : Spacing J P) (hg : FrameAt g c) (hx : steps X)
    (ω : Inputs) (hh : 4*J+100 ≤ h) : ∃ M I, Schedule g c X J P h ω M I := by
  choose M I hM using fun t => mark_exists hs hg hx ω (t*h)
  exact ⟨M,I,hh,hM⟩

namespace Schedule

variable (s : Schedule g c X J P h ω M I)
include s

theorem interval (t : ℕ) :
    t*h ≤ index c (M t) ∧ index c (M t) ≤ t*h+2*J := by
  have ha := (s.atMark t).row
  have hb := (s.atMark t).hi
  unfold index
  omega

theorem increasing : StrictMono (fun t => index c (M t)) := by
  apply strictMono_nat_of_lt_succ
  intro t
  have ha := (s.interval t).2
  have hb := (s.interval (t+1)).1
  rw [Nat.succ_mul] at hb
  have := s.gap
  omega

theorem ordered (htu : t < u) : (M t).point.height ≤ (M u).point.height := by
  have hu := s.increasing htu
  apply (c.height_lt _).le
  simp only [index] at hu
  omega

theorem active (hn : N = W*h+h) (ht : t ≤ W) : Active c P ω X N (M t) := by
  apply (s.atMark t).active
  have := Nat.mul_le_mul_right h ht
  have := s.gap
  omega

theorem family (hn : N = W*h+h) (hu : S ⊆ Finset.range W) :
    Family c P ω X N 2 S M (fun i => M (i+1)) := by
  constructor
  · intro i hi
    have ht := Finset.mem_range.mp (hu hi)
    exact ⟨s.active hn ht.le,s.active hn ht,s.ordered (Nat.lt_succ_self i)⟩
  intro t
  let T := S.filter fun i => index c (M i) ≤ t ∧ t ≤ index c (M (i+1))
  change T.card ≤ 2
  rcases T.eq_empty_or_nonempty with he|he
  · simp [he]
  let l := T.min' he
  have hl : l ∈ T := T.min'_mem he
  have hh := (Finset.mem_filter.mp hl).2.2
  have hs : T ⊆ Finset.Icc l (l+1) := by
    intro i hi
    exact Finset.mem_Icc.mpr ⟨T.min'_le _ hi,
      s.increasing.le_iff_le.mp ((Finset.mem_filter.mp hi).2.1.trans hh)⟩
  exact (Finset.card_le_card hs).trans (by rw [Nat.card_Icc]; omega)

theorem time_used (S : Finset ℕ) :
    timeUsed c S M (fun i => M (i+1)) ≤ S.card*(2*h:ℝ) := by
  rw [timeUsed,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro t _
  have ha := (s.interval t).1
  have hb := (s.interval (t+1)).2
  rw [Nat.succ_mul] at hb
  have := s.gap
  have hh : index c (M (t+1))+1 ≤ 2*h+index c (M t) := by omega
  rw [sub_le_iff_le_add]
  exact_mod_cast hh

theorem charge (hx : steps X) (D : ℝ)
    (hd : ∀ Y P ω N a b (r : ℕ), steps Y → Active c P ω Y N a →
      Active c P ω Y N b → index c a ≤ r → N ≤ index c b+r →
      |payment c Y N ω-(debit c Y ω b-debit c Y ω a)| ≤ D*(r+1))
    (hn : N = W*h+h) : debit c X ω (M W)-debit c X ω (M 0) ≤
      payment c X N ω+D*(h+1) := by
  have ha := (s.interval 0).2
  have hb := (s.interval W).1
  have := s.gap
  have he := hd X P ω N _ _ h hx (s.active hn (Nat.zero_le W)) (s.active hn le_rfl)
    (by omega) (by omega)
  linarith only [abs_le.mp he]

end Schedule

end
end KPZ.Sharp
