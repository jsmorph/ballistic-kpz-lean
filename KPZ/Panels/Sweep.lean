module

public import KPZ.Panels.Basic
public import KPZ.Savings.Cover

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Junction Comparison Savings

variable {f : Point → Corner} {S W : Finset Point} {x t u v τ d a b : ℝ}

theorem walk_segment (h : Cover f τ (b,t) u v S) (hab : a ≤ b)
    (hw : ∀ p ∈ W, ∃ y, a ≤ y ∧ y ≤ b ∧ travel (f p) (y,t) ≤ τ) :
    Cover f τ (a,t) (b-a+u) v (W ∪ S) := by
  induction W using Finset.strongInductionOn generalizing a with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with rfl|hne
    · rw [Finset.empty_union]
      exact h.change_start (by simp [abs_of_nonneg (sub_nonneg.mpr hab)]) (by simp)
    choose! y hy using hw
    obtain ⟨p,hp,hm⟩ := Finset.exists_min_image W y hne
    have hs : Cover f τ (y p,t) (b-y p+u) v (W.erase p ∪ S) := by
      apply ih _ (Finset.erase_ssubset hp) (hy p hp).2.1
      intro q hq
      have hq' := (Finset.mem_erase.mp hq).2
      exact ⟨y q,hm q hq',(hy q hq').2⟩
    rw [← Finset.insert_erase hp,Finset.insert_union]
    exact hs.insert (hy p hp).2.2 (by
      dsimp
      rw [abs_of_nonneg (sub_nonneg.mpr (hy p hp).1)]
      linarith) (by simp)

theorem nearest_point {p : Corner} (hd : 0 ≤ d) (h₁ : |p.2-t| ≤ τ)
    (h₂ : |p.1-x|+|p.2-t| ≤ τ+d) :
    ∃ y, x-d ≤ y ∧ y ≤ x+d ∧ travel p (y,t) ≤ τ := by
  rw [abs_sub_comm p.2] at h₁ h₂
  rcases le_total p.1 (x-d) with hl|hl
  · refine ⟨x-d,le_rfl,by linarith,?_⟩
    rw [travel,abs_of_nonneg (by dsimp; linarith : 0 ≤ (x-d,t).1-p.1)]
    dsimp
    linarith only [h₂,neg_le_abs (p.1-x)]
  rcases le_total p.1 (x+d) with hr|hr
  · exact ⟨p.1,hl,hr,by simpa [travel] using h₁⟩
  refine ⟨x+d,by linarith,le_rfl,?_⟩
  rw [travel,abs_of_nonpos (by dsimp; linarith : (x+d,t).1-p.1 ≤ 0)]
  dsimp
  linarith only [h₂,le_abs_self (p.1-x)]

theorem sweep (h : Cover f τ (x,t) u v S) (hd : 0 ≤ d)
    (hw : ∀ p ∈ W, |(f p).2-t| ≤ τ ∧ |(f p).1-x|+|(f p).2-t| ≤ τ+d) :
    Cover f τ (x,t) (u+4*d) v (W ∪ S) := by
  have hr : Cover f τ (x+d,t) (u+d) v S :=
    h.change_start (by simp [abs_of_nonneg hd,add_comm]) (by simp)
  have hs := walk_segment hr (W := W) (a := x-d) (by linarith)
    (fun p hp => nearest_point hd (hw p hp).1 (hw p hp).2)
  apply hs.change_start _ (by simp)
  dsimp
  rw [show x-d-x = -d by ring,abs_neg,abs_of_nonneg hd]
  linarith

theorem cover_mono {q : Corner} (h : Cover f τ q u v S) (ha : u ≤ a) (hb : v ≤ b) :
    Cover f τ q a b S :=
  h.change_start (by simpa using ha) (by simpa using hb)

end
end KPZ.Panels
