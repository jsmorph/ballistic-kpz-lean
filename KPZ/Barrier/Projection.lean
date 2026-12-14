module

public import KPZ.Barrier.Connect

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields

variable {n i j m : ℕ} {ω : Sample n} {Z : Zone} {x y l u : ℤ} {B : Box}

def clip (l u x : ℤ) := max l (min x u)

theorem clip_mem (h : l ≤ u) (x : ℤ) : clip l u x ∈ Finset.Icc l u := by
  rw [Finset.mem_Icc,clip]
  omega

theorem clip_eq (h : x ∈ Finset.Icc l u) : clip l u x = x := by
  rw [Finset.mem_Icc] at h
  unfold clip
  omega

theorem projection_step (l u x : ℤ) (m : Move) :
    clip l u (m.dest x) = clip l u x ∨
      (x ∈ Finset.Icc l u ∧ m.dest x ∈ Finset.Icc l u) := by
  cases m <;> simp only [Move.dest,clip,Finset.mem_Icc,true_or] <;> omega

theorem project_path {r : History} {p : List Move} (l u : ℤ) (hp : Path r x p) :
    Leg (restrict (Finset.Icc l u) r) (clip l u x) (clip l u (endpoint x p)) 0 := by
  induction hp with
  | nil => exact Leg.wait _ _
  | skip _ _ ih =>
    rw [restrict_cons]
    split
    · exact ih.mono (List.sublist_cons_of_sublist _ (List.Sublist.refl _))
    exact ih
  | @act x r p m _ ih =>
    rw [endpoint,restrict_cons]
    rcases projection_step l u x m with h|⟨hk,hl⟩
    · rw [h] at ih
      split
      · exact ih.mono (List.sublist_cons_of_sublist _ (List.Sublist.refl _))
      exact ih
    rw [ite_eq_left hk,clip_eq hk]
    rw [clip_eq hl] at ih
    obtain ⟨p,hp,he,_⟩ := ih
    exact ⟨m::p,.act m hp,he,Nat.zero_le _⟩

theorem leg_of_clip {ξ : Slice} (hc : Consistent ξ)
    (hx : x ∈ Finset.Icc l u) (hy : y ∈ Finset.Icc l u)
    (h : passageScore x y ξ ≠ ⊥) : Leg (ξ (Finset.Icc l u)) x y 0 := by
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp h
  obtain ⟨A,p,hp,he,_⟩ := score_has_path hk.symm
  have hh := project_path l u hp
  rw [clip_eq hx,he,clip_eq hy,← view_inter hc] at hh
  exact hh.mono (hc.sublist Finset.inter_subset_right)

theorem clip_connect (hc : Coherent ω) (hd : Local Z ω)
    (hz : Z.domain = Finset.Icc l u) (hij : i ≤ j) (hj : j ≤ n)
    (hx : x ∈ Z.domain) (hy : y ∈ Z.domain)
    (h : passageScore x y (slab i j ω) ≠ ⊥) :
    Connect Z ω i j x y (speed*span i j) := by
  have he : Leg (slab i j ω Z.domain) x y 0 := by
    rw [hz] at hx hy ⊢
    exact leg_of_clip (slab_consistent hc hij hj) hx hy h
  simpa using connect_of_leg hc hd hij hj hy he

theorem clip_contraction (l u x y : ℤ) :
    dist (clip l u x) (clip l u y) ≤ dist x y := by
  unfold dist clip
  rw [← Int.cast_sub,← Int.cast_sub,← cast_abs_int,← cast_abs_int,Nat.cast_le]
  omega

theorem inset_close (h : x ∈ Finset.Icc l u) (m : ℕ) :
    dist x (clip (l+m) (u-m) x) ≤ m := by
  rw [Finset.mem_Icc] at h
  apply window_dist
  rw [mem_window,clip]
  omega

theorem inset_band (h : x ∈ Finset.Icc (l+m) (u-m)) :
    band x m ⊆ Finset.Icc l u := by
  intro z hz
  rw [mem_band,← Int.cast_sub,← cast_abs_int,Nat.cast_le] at hz
  rw [Finset.mem_Icc] at h ⊢
  omega

end
end KPZ.Barrier
