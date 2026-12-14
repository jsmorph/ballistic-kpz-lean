module

public import KPZ.Approach
public import KPZ.StripTrials
public import KPZ.StopCost

@[expose] public section

namespace KPZ

open MeasureTheory Filter
open scoped NNReal
noncomputable section

variable {H n a s j : ℕ} {b m R η ε p : ℝ} {x y : ℤ} {τ : ℝ≥0}

theorem Leg.tilted_lower {B : Box} {ω : Slice} {k : ℕ} (h : Leg (ω B) 0 y k)
    (hd : FiniteDepth ω 0) (p : ℝ) : k + p*(y:ℝ) ≤ tilted p 0 ω := by
  obtain ⟨w,hw,rfl,hk⟩ := h
  rw [endpoint_disp,zero_add]
  exact le_trans (add_le_add (Nat.cast_le.mpr hk) le_rfl)
    ((hw.le_tiltBest p).trans (hd.le_tilted p B))

theorem Leg.grid_append {c d S : ℝ} {x' : ℤ} {k l : ℕ} {ω : Fin H → Slice}
    (h : passageScore 0 y (collapse (part 0 a ω)) = ↑k)
    (g : Leg (stripHistory c d S (part a n ω)) y x' l)
    (ht : a+n ≤ H) (hc : ∀ i, Consistent (ω i))
    (hd : FiniteDepth (collapse (part 0 (a+n) ω)) 0) (p : ℝ) :
    ((k+l : ℕ):ℝ) + p*(x':ℝ) ≤ gridMax p (part 0 (a+n) ω) := by
  have hp {i d : ℕ} (hi : i+d ≤ H) (u : Fin d) : Consistent (part i d ω u) := by
    rw [part_apply hi]; exact hc _
  obtain ⟨A,w,hw,e,he⟩ := score_has_path h
  obtain ⟨B,hB,hA⟩ := ((eventually_covers c d S n).and (eventually_ge_atTop A)).exists
  have ha : Leg (collapse (part 0 a ω) B) 0 y k :=
    (show Leg (collapse (part 0 a ω) A) 0 y k from ⟨w,hw,e,he.ge⟩).mono
      ((collapse_consistent (hp (by omega))).sublist hA)
  have hg := ha.append (g.mono (strip_sub_collapse hB (hp ht)))
  apply Leg.tilted_lower (B := B) _ hd
  rw [part_add (show 0+a+n ≤ H by omega),collapse_append,zero_add]
  exact hg

theorem trial_gain {ω : Fin H → Slice} (ht : a+n ≤ H) (hc : ∀ i, Consistent (ω i))
    (hd : FiniteDepth (collapse (part 0 (a+n) ω)) 0)
    (h : trial (b*τ) (R*s) n a x ω ∈
      fastSet 0 (b*τ) (R*s) (-m) ((profile b - m*b)*(n*(τ:ℝ)) + ε*s) n)
    (ha : collapse (part 0 a ω) ∉ approachFailure b m R η s j a x τ) :
    (profile b - m*b)*((a+n:ℕ)*(τ:ℝ)) + ε*s - η*(j+1:ℝ)*s ≤
      gridMax (-m) (part 0 (a+n) ω) := by
  obtain ⟨u,v,l,hcros,hl⟩ := h
  have hs := trial_hit hcros
  obtain ⟨k,hk,hg⟩ : ∃ k : ℕ, passageScore 0 (u+x) (collapse (part 0 a ω)) = ↑k ∧
      (profile b - m*b)*(a*(τ:ℝ)) - η*(j+1:ℝ)*s ≤ (k:ℝ) - m*(u+x : ℤ) :=
    of_not_not fun he => ha ⟨_,hs.1,he⟩
  apply le_trans _ (Leg.grid_append hk hs.2.2 ht hc hd (-m))
  push_cast at hg ⊢
  linarith

def missed (d R : ℝ) (n : ℕ) (a : ℕ → ℕ) (x : ℕ → ℤ) (A : Set History)
    (j : ℕ) : Set (Fin H → Slice) :=
  {ω | ∀ i ∈ Finset.range j, trial d R n (a i) (x i) ω ∉ A}

theorem missed_zero (d R : ℝ) (n : ℕ) (a : ℕ → ℕ) (x : ℕ → ℤ) (A : Set History) :
    missed (H := H) d R n a x A 0 = Set.univ := by
  ext; simp [missed]

theorem missed_mono {d R : ℝ} {a : ℕ → ℕ} {x : ℕ → ℤ} {A : Set History} :
    missed (H := H) d R n a x A (j+1) ⊆ missed d R n a x A j :=
  fun _ h i hi => h i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))

theorem first_trial {d R : ℝ} {a : ℕ → ℕ} {x : ℕ → ℤ} {A : Set History} {ω : Fin H → Slice}
    (h : ω ∈ missed d R n a x A j \ missed d R n a x A (j+1)) :
    trial d R n (a j) (x j) ω ∈ A := by
  by_contra hno
  apply h.2
  intro i hi
  have := Finset.mem_range.mp hi
  rcases (Nat.lt_succ_iff.mp this).eq_or_lt with rfl|he
  · exact hno
  exact h.1 i (Finset.mem_range.mpr he)

theorem missed_measurable (d R : ℝ) (n : ℕ) (a : ℕ → ℕ) (x : ℕ → ℤ)
    (A : Set History) (j : ℕ) : MeasurableSet (missed (H := H) d R n a x A j) := by
  unfold missed
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (MeasurableSet.of_discrete.preimage (measurable_trial _ _ _ _ _)).compl

theorem known_missed {d R : ℝ} {a : ℕ → ℕ} {x : ℕ → ℤ} {A : Set History} {k : ℕ}
    (hk : ∀ i < j, a i + n ≤ k) : Known k (missed (H := H) d R n a x A j) := by
  refine ⟨missed_measurable _ _ _ _ _ _ _,?_⟩
  intro ω ν h
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have hp : part (a i) n ω = part (a i) n ν := by
    funext v
    unfold part
    split
    · apply h
      have := hk i (Finset.mem_range.mp hi)
      simp only
      omega
    · rfl
  rw [trial,trial,hp]

end
end KPZ
