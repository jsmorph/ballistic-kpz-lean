module

public import KPZ.Gain.Increases

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open Response Response.Coordinates
open scoped ENNReal NNReal
noncomputable section

variable {n N M : ℕ} {K : Type} {s : ℝ≥0}

open Range Fields Calibration Barrier
open CurvatureVariance.Infra.Entropy

variable {L T : ℕ} {P : Partition s K} {u δ α : ℝ}

open MarkedRows

namespace Coding

open Decoder

variable [Fintype K] {c : Coding P N u δ α} {x : ℕ → ℤ} {R : Fin n → ℝ}
  {p : Pair n N K} {m : Fin M} {i : Fin n} {k : K}

omit [Fintype K] in
theorem single_other (c : Coding P N u δ α) (p : Pair n N K) (i : Fin n) (k : K)
    {B : Box} (h : ∀ z ∈ B, P.tag z ≠ k) :
    c.sample p.1 i B = c.sample (fresh {Sum.inl (i,k)} p) i B := by
  apply render_congr
  intro z hz
  simp [split,fresh,splice,h z hz]

theorem outside (hP : P.Fits L M T) (c : Coding P N u δ α) (p : Pair n N K) (i : Fin n) (k : K)
    (m : Fin M) (hp : c.Reads p.1) (hq : c.Reads (fresh {Sum.inl (i,k)} p))
    {a : ℤ} {r : ℝ} (h : ¬P.hit k (a+column s m) r) :
    c.frame m p.1 i (vicinity s a r) =
      c.frame m (fresh {Sum.inl (i,k)} p) i (vicinity s a r) := by
  by_cases hk : P.active k
  · apply congrArg (List.map _)
    apply single_other
    intro z hz he
    apply h
    refine ⟨hk,z,he,?_⟩
    have hb : z - column s m ∈ vicinity s a r := by
      simpa [boxes,Finset.mem_map_equiv,sub_eq_add_neg] using hz
    rw [mem_vicinity,Int.cast_sub] at hb
    rw [Int.cast_add,add_comm,← sub_sub]
    exact hb
  have he : fresh {Sum.inl (i,k)} p = p.1 := by
    funext b
    by_cases hb : b = Sum.inl (i,k)
    · subst b
      exact (hq.inactive (b := (i,k)) hP hk).trans (hp.inactive hP hk).symm
    simp [fresh,splice,hb]
  rw [he]

theorem must_hit (hP : P.Fits L M T)
    (hp : c.Reads p.1) (hq : c.Reads (fresh {Sum.inl (i,k)} p))
    (hω : RegularSample (c.frame m p.1)) (hν : RegularSample (c.frame m (fresh {Sum.inl (i,k)} p)))
    (hx : Chosen s (c.frame m p.1) x R)
    (h : 0 < rise (c.costFn m) {Sum.inl (i,k)} p) :
    P.hit k (x i.val+column s m) (R i) := by
  by_contra ha
  have he : ({Sum.inl (i,k)} : Set (Coord n K)) ⊆ row ⁻¹' {i} :=
    Set.singleton_subset_iff.mpr rfl
  exact h.not_ge (max_le (avoid_step hω hν hx (fun _ hj => c.other_row m he hj p)
    (outside hP c p i k m hp hq ha)) le_rfl)

theorem padded_attained (hP : P.Fits L M T)
    (hx : Chosen s (c.frame m p.1) x R) (hb : P.padded (x i.val+column s m) (R i)) :
    Attained s (P.box (P.tag (x i.val+column s m))) (x i.val+column s m)
      (x (i.val+1)+column s m) (c.sample p.1 i) := by
  apply global_attained
  apply hx.leg i
  intro y hy
  have hh := hP.padded hb (y+column s m) (by
    rw [Int.cast_add,Int.cast_add,add_sub_add_right_eq_sub]
    exact hy)
  simpa using sub_mem hh (column s m)

theorem retained (hP : P.Fits L M T)
    (hu : 0 ≤ u) (t : Finset (Fin n × K))
    (hp : c.Reads p.1) (hq : c.Reads (fresh (rowMask t i) p))
    (hω : RegularSample (c.frame m p.1))
    (hν : RegularSample (c.frame m (fresh (rowMask t i) p)))
    (hx : Chosen s (c.frame m p.1) x R)
    (hb : P.padded (x i.val+column s m) (R i))
    (ht : (i,P.tag (x i.val+column s m)) ∉ t)
    (hg : c.sample p.1 i ∈ c.good (P.tag (x i.val+column s m)))
    (hg' : c.sample (fresh (rowMask t i) p) i ∈ c.good (P.tag (x i.val+column s m))) :
    rise (c.costFn m) (rowMask t i) p ≤ u := by
  let k := P.tag (x i.val+column s m)
  have ht' : Sum.inl (i,k) ∉ rowMask t i := fun h => ht h.1
  have he : c.code k (c.sample p.1 i (P.box k)) =
      c.code k (c.sample (fresh (rowMask t i) p) i (P.box k)) := by
    rw [hp.label (i,k),hq.label (i,k)]
    simp [fresh,splice,ht']
    rfl
  have ha : x i.val+column s m ∈ P.box k := (hP.mem _ _).mpr ⟨hb.1,rfl⟩
  have hd : x (i.val+1)+column s m ∈ P.box k := by
    apply hP.padded hb
    rw [Int.cast_add,Int.cast_add,add_sub_add_right_eq_sub]
    exact hx.jump i
  obtain ⟨hr,hc⟩ := c.compare k _ hg _ hg' he _ ha _ hd (padded_attained hP hx hb)
  apply max_le _ hu
  refine compare_step hω hν hx (fun _ hj => c.other_row m (rowMask_within t i) hj p) ?_ ?_
  · simpa only [frame,Decoder.frame,move,score_shift] using hr
  · simpa only [frame,Decoder.frame,move,Q0_shift] using hc

end Coding

end
end KPZ.Gain
