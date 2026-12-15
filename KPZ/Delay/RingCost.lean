module

public import KPZ.Delay.Shell

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {U M H L k : ℕ} {d j : ℤ} {p q r : History} {i : Bool} {b : ℝ}

def Input (d : ℤ) (i : Bool) (b : ℝ) (L : ℕ) (p q : History) (jk : ℤ × ℕ) :=
  {r : History | Hit d i jk.1 p r q ∧ Favor d i (p ++ (r ++ q)) b ∧
      Selected jk.1 jk.2 r ∧ (restrict (window jk.1 (jk.2+1)) r).length ≤ L}

def Output (d : ℤ) (i : Bool) (b : ℝ) (M : ℕ) (p q : History) (jk : ℤ × ℕ) :=
  {w : History | Hit d i jk.1 p (restrict (window 0 M) w) q ∧
      Selected jk.1 jk.2 (restrict (window 0 M) w) ∧ Earn M d b p w q}

theorem input_output (hd : 0 < d) (hB : window j (k+1) ⊆ window 0 M) :
    (historyLaw (window 0 M) 1).real (Input d i b L p q (j,k)) ≤
      cost L * (historyLaw (extended M) 1).real (Output d i b M p q (j,k)) := by
  let B := window j (k+1)
  have hj : j ∈ B := mem_window.mpr (by omega)
  have hy : neighbor i j ∈ B := mem_window.mpr (by have := neighbor_step i j; omega)
  apply charge (extra_out M) hB
  rintro r ⟨⟨a,c,m,n,rfl,h⟩,hb,hs,hl⟩ hr
  have he : extra M ∉ B := fun hx => extra_out M (hB hx)
  have ha := inserted (a := a) (c := c) he hj
  refine ⟨hl,_,ha.1,ha.2.1,ha.2.2,?_⟩
  intro w hw hu
  have h₀ : restrict B w = restrict B (a ++ j::c) := by
    rw [← restrict_restrict (Finset.subset_insert (extra M) B) w,hw]
    exact ha.2.2
  have h₁ := Selected.mono hs (mem_match hr hB h₀ hu)
  have h₂ : restrict (window 0 M \ B) (a ++ j::c) =
      restrict (window 0 M \ B) (restrict (window 0 M) w) := by
    rw [restrict_restrict Finset.sdiff_subset,hu]
  obtain ⟨h₃,h₄⟩ := insert_reward h hb hd hj hy hB hw h₂ (hs.1.split hr)
    (h₁.1.split (fun x hx => (mem_restrict.mp hx).2))
  exact ⟨h₃,h₁,h₄⟩

def Prepared (H L : ℕ) (j : ℤ) (r : History) :=
  ∃ k < H, Selected j k r ∧ (restrict (window j (k+1)) r).length ≤ L

def Good (d : ℤ) (i : Bool) (U H L : ℕ) (p r q : History) :=
  ∃ j ∈ window 0 U, Hit d i j p r q ∧ Prepared H L j r

def Won (d : ℤ) (b : ℝ) (M : ℕ) (p w q : History) :=
  Change d p (restrict (window 0 M) w) q ∧ Earn M d b p w q

theorem ring_cost (hd : 0 < d) (hM : U + H ≤ M) (p q : History) (i : Bool) (b : ℝ) (L : ℕ) :
    (historyLaw (window 0 M) 1).real {r | Good d i U H L p r q ∧ Favor d i (p ++ (r ++ q)) b} ≤
      cost L * (historyLaw (extended M) 1).real {w | Won d b M p w q} := by
  let S := window 0 U ×ˢ Finset.range H
  let A := Input d i b L p q
  let E := Output d i b M p q
  have h₁ : {r | Good d i U H L p r q ∧ Favor d i (p ++ (r ++ q)) b} ⊆ ⋃ jk ∈ S, A jk := by
    rintro r ⟨⟨j,hj,h,⟨k,hk,hs,hl⟩⟩,hb⟩
    exact Set.mem_iUnion₂.mpr ⟨(j,k),Finset.mem_product.mpr ⟨hj,Finset.mem_range.mpr hk⟩,h,hb,hs,hl⟩
  have h₂ : (⋃ jk ∈ S, E jk) ⊆ {w | Won d b M p w q} := by
    apply Set.iUnion₂_subset
    rintro _ _ w ⟨h,_,he⟩
    exact ⟨h.change hd,he⟩
  have h₃ : (S : Set _).PairwiseDisjoint E := by
    apply Set.pairwiseDisjoint_iff.mpr
    rintro ⟨j,k⟩ _ ⟨j',k'⟩ _ ⟨w,⟨h,hs,_⟩,⟨h',hs',_⟩⟩
    obtain rfl : j = j' := h.unique hd h'
    exact Prod.ext rfl (hs.unique hs')
  refine (measureReal_mono h₁ (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le S A).trans ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_left (measureReal_mono h₂ (measure_ne_top _ _)) (cost_pos _).le)
  rw [measureReal_biUnion_finset h₃ (fun _ _ => .of_discrete) (fun _ _ => measure_ne_top _ _),Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  rintro ⟨j,k⟩ hjk
  obtain ⟨hj,hk⟩ := Finset.mem_product.mp hjk
  rw [mem_window] at hj
  rw [Finset.mem_range] at hk
  exact input_output hd (fun x hx => mem_window.mpr (by rw [mem_window] at hx; omega))

end
end KPZ.Delay
