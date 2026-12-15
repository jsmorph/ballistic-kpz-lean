module

public import KPZ.Turns.Walls

@[expose] public section

namespace KPZ.RoadUpper

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad Barrier
open scoped Witness

variable {α r s t p q : ℝ} {i j n h H R : ℕ} {x y z : ℤ} {ω : Sample n} {D : Box}

def flight (n : ℕ) (S U : Set ℤ) (r : ℝ) :=
  link (n := n) (block 0 n S) (block 0 n U) r

theorem flight_of_visit {S U : Set ℤ} {m k : ℕ} (hv : Visit (slices ω D) S U m k)
    (hr : speed*m-k < r) : ω ∈ flight n S U r := by
  exact crossing_link (zero_add n).le ω D (by rw [part_self]; exact ⟨m,k,hv,hr⟩)

theorem hit_wall {u v : List Move} {k : ℕ}
    (hp : Path (slab 0 n ω D) 0 (u++v))
    (hy : endpoint 0 (u++v) = y) (hz : endpoint 0 u = z)
    (hk : k ≤ score (u++v)) (hc : speed*n-k < r)
    (hU : ω ∉ flight n Set.univ {y} (-s)) :
    ω ∈ flight n {0} {z} (r+s+speed) := by
  rw [slab,Nat.sub_zero,part_self,collapse] at hp
  obtain ⟨c,d,hr,h₁,h₂⟩ := hp.split_moves
  obtain ⟨p,q,i,j,hcut,hi,hj,he,he',hl⟩ := cut_flatten hr
  rw [endpoint_append] at hy
  have ha : Visit p {0} {z} i.length (score u) :=
    ⟨i,hi.isInfix,rfl,0,rfl,z,rfl,u,he.symm ▸ h₁,hz,le_rfl⟩
  have hb : Visit q Set.univ {y} j.length (score v) :=
    ⟨j,hj.isInfix,rfl,_,Set.mem_univ _,y,rfl,v,he'.symm ▸ h₂,hy,le_rfl⟩
  have hh : -s ≤ speed*j.length-score v :=
    le_of_not_gt fun h => hU (flight_of_visit (hb.mono hcut.right) h)
  apply flight_of_visit (ha.mono hcut.left)
  rw [slices_length] at hl
  rw [score_append] at hk
  have h₃ : (i.length:ℝ)+j.length ≤ n+1 := by exact_mod_cast hl
  have h₄ : (k:ℝ) ≤ score u+score v := by exact_mod_cast hk
  linarith only [hc,hh,h₄,mul_le_mul_of_nonneg_left h₃ speed_pos.le]

theorem restricted_leg (hc : Coherent ω) (ho : slab 0 n ω ∈ offer n 0 y r)
    (hU : ω ∉ flight n Set.univ {y} (-s))
    (hl : ω ∉ flight n {0} {-(R:ℤ)} (r+s+speed))
    (hr : ω ∉ flight n {0} {(R:ℤ)} (r+s+speed)) :
    ∃ k : ℕ, Leg (slab 0 n ω (window 0 R)) 0 y k ∧ speed*n-k < r := by
  obtain ⟨D,k,⟨w,hw,hy,hk⟩,h⟩ := ho
  rw [NNReal.coe_natCast] at h
  rcases Turns.path_or_wall hw (by omega : -(R:ℤ) ≤ 0) (by omega : (0:ℤ) ≤ R) with
    hh|⟨u,v,rfl,he⟩
  · have he : window 0 R = Finset.Icc (-(R:ℤ)) R := by simp [window]
    have hs := slab_consistent hc (Nat.zero_le n) le_rfl
    rw [← he,← view_inter hs] at hh
    exact ⟨k,(show Leg (slab 0 n ω (D ∩ window 0 R)) 0 y k from
      ⟨w,hh,hy,hk⟩).mono (hs.sublist Finset.inter_subset_right),h⟩
  rcases he with he|he
  · exact False.elim (hl (hit_wall hw hy he hk h hU))
  exact False.elim (hr (hit_wall hw hy he hk h hU))

theorem confined_path (hc : Coherent ω) (hy : y.natAbs ≤ R)
    (ho : slab 0 n ω ∈ offer n 0 y r)
    (hS : ω ∉ flight n {0} Set.univ (-s))
    (hU : ω ∉ flight n Set.univ {y} (-s))
    (hl : ω ∉ flight n {0} {-(R:ℤ)} (r+s+speed))
    (hr : ω ∉ flight n {0} {(R:ℤ)} (r+s+speed)) :
    Crossing (window 0 R) ω {0} {y} (r+2*s) := by
  obtain ⟨k,hk,h⟩ := restricted_leg hc ho hU hl hr
  let B := window 0 R
  let Z : Zone := ⟨B, ∑ i : Fin n, ∑ z ∈ B, (depth (ω i B) z:ℝ),by positivity⟩
  have hd : Local Z ω := by
    intro i z hz
    change (depth (ω i B) z:ℝ) ≤ ∑ j : Fin n, ∑ z ∈ B, (depth (ω j B) z:ℝ)
    apply le_trans _ (Finset.single_le_sum (f := fun j => ∑ z ∈ B, (depth (ω j B) z:ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun z => (depth (ω i B) z:ℝ)) (fun _ _ => by positivity) hz
  obtain ⟨P,hp,hx,hy,he⟩ := connect_of_leg hc hd (Nat.zero_le n) le_rfl
    (show y ∈ Z.domain by change y ∈ window 0 R; simpa) hk
  have ht := hp.trip hc
  refine ⟨P,ht,hx,hy,?_⟩
  intro i j _ hij hj
  have ha : -s ≤ charge P 0 i := le_of_not_gt
    (fun h => hS (link_of_trip ht (Nat.zero_le i) (hij.trans hj) hx (Set.mem_univ _) h))
  have hb : -s ≤ charge P j n := le_of_not_gt
    (fun h => hU (link_of_trip ht hj le_rfl (Set.mem_univ _) hy h))
  rw [span,Nat.cast_zero,sub_zero] at he
  unfold charge at *
  linarith


theorem confined_prob (hy : y.natAbs ≤ R) (n : ℕ) (r s : ℝ) :
    (clocks n).real (offer n 0 y r) ≤
      (grid 1 n).real {ω | Crossing (window 0 R) ω {0} {y} (r+2*s)} +
      ((grid 1 n).real (flight n {0} Set.univ (-s)) +
       (grid 1 n).real (flight n Set.univ {y} (-s)) +
       ((grid 1 n).real (flight n {0} {-(R:ℤ)} (r+s+speed)) +
        (grid 1 n).real (flight n {0} {(R:ℤ)} (r+s+speed)))) := by
  have hm : MeasurePreserving (slab 0 n) (grid 1 n) (clocks n) := by
    simpa using (slab_law (Nat.zero_le n) le_rfl)
  rw [← hm.measureReal_preimage (offer_measurable _ _ _ _).nullMeasurableSet]
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add le_rfl
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
      (measureReal_union_le _ _)))))
  apply real_mono_ae
  filter_upwards [coherent_ae 1 n] with ω hc h
  by_cases hS : ω ∈ flight n {0} Set.univ (-s)
  · exact Or.inr (Or.inl (Or.inl hS))
  by_cases hU : ω ∈ flight n Set.univ {y} (-s)
  · exact Or.inr (Or.inl (Or.inr hU))
  by_cases hl : ω ∈ flight n {0} {-(R:ℤ)} (r+s+speed)
  · exact Or.inr (Or.inr (Or.inl hl))
  by_cases hr : ω ∈ flight n {0} {(R:ℤ)} (r+s+speed)
  · exact Or.inr (Or.inr (Or.inr hr))
  exact Or.inl (confined_path hc hy h hS hU hl hr)

end
end KPZ.RoadUpper
