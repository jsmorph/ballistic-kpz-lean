module

public import KPZ.StripBounds

@[expose] public section

namespace KPZ

open MeasureTheory Filter ProbabilityTheory
open scoped NNReal
noncomputable section

variable {H n : ℕ} {c d R p u : ℝ} {x y z : ℤ} {r : History} {k : ℕ}

def trial (d R : ℝ) (n a : ℕ) (x : ℤ) (ω : Fin H → Slice) : History :=
  (stripHistory (x : ℝ) d R (part a n ω)).map (Equiv.addRight x).symm

theorem hit_shift (x : ℤ) (h : StripHit 0 d R n (r.map (Equiv.addRight x).symm) y z k) :
    StripHit (x : ℝ) d R n r (y+x) (z+x) k := by
  refine ⟨?_,?_,?_⟩
  · simpa using h.1
  · rw [mem_band, Int.cast_add, show (z:ℝ)+x-(x+d*n) = z-(0+d*n) by ring]
    exact mem_band.mp h.2.1
  · simpa using h.2.2.shift x

theorem trial_hit {a : ℕ} {ω : Fin H → Slice}
    (h : StripHit 0 d R n (trial d R n a x ω) y z k) :
    StripHit (x : ℝ) d R n (stripHistory x d R (part a n ω)) (y+x) (z+x) k :=
  hit_shift x h

theorem hit_shift_back (x : ℤ) (h : StripHit x d R n r y z k) :
    StripHit 0 d R n (r.map (Equiv.addRight x).symm) (y-x) (z-x) k := by
  refine ⟨?_,?_,?_⟩
  · simpa using h.1
  · rw [mem_band, Int.cast_sub,show (z:ℝ)-x-(0+d*n) = z-(x+d*n) by ring]
    exact mem_band.mp h.2.1
  · simpa [sub_eq_add_neg] using h.2.2.shift (-x)

theorem shift_fast (x : ℤ) :
    r.map (Equiv.addRight x).symm ∈ fastSet 0 d R p u n ↔ r ∈ fastSet x d R p u n := by
  constructor
  · rintro ⟨a,b,l,h,hs⟩
    exact ⟨a+x,b+x,l,hit_shift x h,by simpa using hs⟩
  · rintro ⟨a,b,l,h,hs⟩
    exact ⟨a-x,b-x,l,hit_shift_back x h,by simpa using hs⟩

theorem boxes_band (x : ℤ) (c R : ℝ) : boxes (Equiv.addRight x) (band c R) = band (x+c) R := by
  ext y
  simp only [boxes,Equiv.coe_fn_mk,Finset.mem_map_equiv,mem_band]
  change |((y-x : ℤ) : ℝ)-c| ≤ R ↔ _
  rw [Int.cast_sub,sub_sub]

theorem trial_shift (d R : ℝ) (n a : ℕ) (x : ℤ) (ω : Fin H → Slice) :
    trial d R n a x ω = stripHistory 0 d R
      (fun i => relabel (Equiv.addRight x) (part a n ω i)) := by
  unfold trial stripHistory observe bands relabel
  simp only [zero_add,boxes_band,List.map_flatten,List.map_ofFn,Function.comp_def]

theorem trial_prob (τ : ℝ≥0) (d R : ℝ) (A : Set History) {a : ℕ} (x : ℤ)
    (ha : a+n ≤ H) : (grid τ H).real {ω | trial d R n a x ω ∈ A} =
      stripProb τ n 0 d R A := by
  have h := (measurePreserving_pi (fun _ : Fin n => clocks τ) (fun _ => clocks τ)
    (fun _ => relabel_clocks (Equiv.addRight x) τ)).comp (part_grid τ ha)
  simp_rw [trial_shift]
  exact h.measureReal_preimage ((MeasurableSet.of_discrete (s := A)).preimage
    (measurable_stripHistory _ _ _)).nullMeasurableSet

theorem stripProb_shift (τ : ℝ≥0) (n : ℕ) (x : ℤ) (d R p u : ℝ) :
    stripProb τ n x d R (fastSet x d R p u n) =
      stripProb τ n 0 d R (fastSet 0 d R p u n) := by
  rw [← trial_prob τ d R _ x (show 0+n ≤ n by omega)]
  simp only [trial,part_self,shift_fast,stripProb]
  rfl


@[fun_prop] theorem measurable_trial (d R : ℝ) (n a : ℕ) (x : ℤ) :
    Measurable (trial (H := H) d R n a x) :=
  (Measurable.of_discrete (f := List.map (Equiv.addRight x).symm)).comp
    ((measurable_stripHistory _ _ _).comp (measurable_part _ _))

def readTrial (n a : ℕ) (x : ℤ) (v : Fin H → History) : History :=
  (List.ofFn fun i : Fin n =>
    if h : a+i.val < H then v ⟨a+i.val,h⟩ else []).flatten.map (Equiv.addRight x).symm

theorem trial_eq_read (d R : ℝ) (n a : ℕ) (x : ℤ) (ω : Fin H → Slice) :
    trial d R n a x ω =
      readTrial n a x (observe (bands ((x:ℝ)-d*a) d R) ω) := by
  unfold trial stripHistory readTrial
  congr 3
  funext i
  unfold observe bands part
  by_cases h : a+i.val < H
  · simp only [dite_eq_left h,Nat.cast_add]
    rw [show (x:ℝ)-d*a+d*((a:ℝ)+i.val) = x+d*i.val by ring]
  · simp only [dite_eq_right h]

theorem trial_misses {ι : Type*} (τ : ℝ≥0) (n H : ℕ) (d R : ℝ) (A : Set History)
    (S : Finset ι) (a : ι → ℕ) (x : ι → ℤ)
    (hd : Pairwise (fun i j => 2*R < |((x i : ℝ) - d*a i) - ((x j : ℝ) - d*a j)|))
    (ht : ∀ j ∈ S, a j+n ≤ H) :
    (grid τ H).real {ω | ∀ j ∈ S, trial d R n (a j) (x j) ω ∉ A} =
      (1 - stripProb τ n 0 d R A)^S.card := by
  let D := fun i => bands (n := H) ((x i:ℝ)-d*a i) d R
  have hh : Pairwise (fun i j => ∀ k, Disjoint (D i k) (D j k)) := by
    intro i j hij k
    apply disjoint_band
    rw [add_sub_add_right_eq_sub,← two_mul]
    exact hd hij
  have hi : iIndepFun (fun i => trial (H := H) d R n (a i) (x i)) (grid τ H) := by
    have he : (fun i => trial (H := H) d R n (a i) (x i)) =
        fun i => readTrial n (a i) (x i) ∘ observe (D i) :=
      funext fun _ => funext fun _ => trial_eq_read _ _ _ _ _ _
    rw [he]
    exact (grid_iIndep D hh τ).comp _ (fun _ => .of_discrete)
  rw [independent_misses hi (fun _ => measurable_trial _ _ _ _ _) (fun _ => A)
    (fun _ => .of_discrete) S,← Finset.prod_const]
  exact Finset.prod_congr rfl fun i h => congrArg (1-·) (trial_prob _ _ _ _ _ (ht i h))

end
end KPZ
