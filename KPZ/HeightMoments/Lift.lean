module

public import KPZ.HeightMoments.Ledger

@[expose] public section

namespace KPZ.HeightMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Barrier

variable {n j : ℕ} {t : ℝ≥0} {ξ : Timeline} {D : Box} {P : Track} {p : List ℕ}

def units (n : ℕ) (ξ : Timeline) : Sample n :=
  fun i => ξ (i.val,↑(i.val+1:ℕ))

theorem units_law (n : ℕ) : MeasurePreserving (units n) process (grid 1 n) := by
  have h : StrictMono (fun i : Fin (n+1) => (i.val:ℝ)) :=
    fun _ _ hij => Nat.cast_lt.mpr hij
  have hh := partition_law h
  unfold units
  simpa only [grid,Fin.val_castSucc,Fin.val_succ,duration,Nat.cast_add,Nat.cast_one,
    add_sub_cancel_left,Real.toNNReal_one] using hh

def Follows (ξ : Timeline) (D : Box) (p : List ℕ) (P : Track) (j : ℕ) :=
  ∀ i k : ℕ, i ≤ k → k ≤ j →
    speed*((k:ℝ)-i)-(ledger ξ D p k - ledger ξ D p i) ≤ P.cost k - P.cost i

theorem Ordered.keep (h : Ordered t ξ) (hj : (j:ℝ) ≤ t)
    {x y : ℤ} (hp : Itinerary (ξ (0,j) D) x y p) (q : List ℕ) (i : ℕ) (hi : i ≤ j) :
    ledger ξ D (p++q) i = ledger ξ D p i := by
  apply earned_append
  rw [hp.length]
  have hi' := Nat.cast_le (α := ℝ) |>.mpr hi
  exact h.length (cut_nat _ (hi'.trans hj)) (cut_nat _ hj) hi' D

theorem Ordered.lift (h : Ordered t ξ) (hn : (n:ℝ) ≤ t)
    (hp : Trip D (fun i => units n ξ i D) P) (j : ℕ) (hj : j ≤ n) :
    ∃ p, Itinerary (ξ (0,j) D) (P.site 0) (P.site j) p ∧ Follows ξ D p P j := by
  induction j with
  | zero =>
    refine ⟨[],by rw [Nat.cast_zero,h.zero];exact .nil _,?_⟩
    intro i k hi hk
    rw [show i=0 by omega,show k=0 by omega]
    simp
  | succ j ih =>
    obtain ⟨p,hr,hf⟩ := ih (by omega)
    obtain ⟨m,hm,he⟩ := hp.2 ⟨j,hj⟩
    change P.cost (j+1)-P.cost j = speed-m at he
    obtain ⟨q,hq,hq'⟩ := itinerary_of_leg hm
    have hj' := (Nat.cast_le.mpr hj).trans hn
    have hj₀ : (j:ℝ) ≤ (↑(j+1:ℕ):ℝ) := by simp
    have hk := h.keep (hj₀.trans hj') hr q
    have hh : Itinerary (ξ (0,↑(j+1:ℕ)) D) (P.site 0) (P.site (j+1)) (p++q) := by
      rw [h.append (cut_nat _ (hj₀.trans hj')) (cut_nat _ hj') hj₀]
      exact hr.append hq
    refine ⟨p++q,hh,?_⟩
    intro i k hi hl
    rcases hl.eq_or_lt with rfl|hl
    · rcases hi.eq_or_lt with rfl|hi
      · simp
      have hi := Nat.le_of_lt_succ hi
      have hv := hf i j hi le_rfl
      rw [hk i hi,ledger,earned_end hh,List.sum_append,Nat.cast_succ,Nat.cast_add]
      rw [ledger,earned_end hr] at hv
      linarith only [he,hv,Nat.cast_le (α := ℝ) |>.mpr hq']
    have hl := Nat.le_of_lt_succ hl
    rw [hk k hl,hk i (hi.trans hl)]
    exact hf i k hi hl

theorem Ordered.follow (h : Ordered t ξ) (hn : (n:ℝ) ≤ t)
    (hp : Trip D (fun i => units n ξ i D) P)
    (h₀ : P.site 0 = 0) (h₁ : P.site n = 0) :
    ∃ p, Returns t ξ D p ∧ Follows ξ D p P n := by
  obtain ⟨p,hr,hf⟩ := h.lift hn hp n le_rfl
  rw [h₀,h₁] at hr
  obtain ⟨q,hq,_⟩ := itinerary_of_leg (Leg.wait (ξ (n,t) D) 0)
  refine ⟨p++q,⟨by rw [← h₀];exact hp.1 _ (Nat.zero_le _),?_⟩,?_⟩
  · rw [h.append (cut_nat _ hn) (cut_end t) hn]
    exact hr.append hq
  intro i k hi hk
  rw [h.keep hn hr _ k hk,h.keep hn hr _ i (hi.trans hk)]
  exact hf i k hi hk

end
end KPZ.HeightMoments
