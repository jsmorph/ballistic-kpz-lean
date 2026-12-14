module

public import KPZ.Lower.Maximum

@[expose] public section

namespace KPZ.Lower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Junction Tests Hull Realize ProbabilityTheory KPZ.Lattice

variable {c : Setup} {P L : ℕ} {z : Point} {S : Finset Point} {A p : ℝ}

theorem as_list (h : Tour z L S) :
    ∃ w : List Point, w.toFinset = S ∧ w.Nodup ∧ Lattice.cost z w ≤ L := by
  induction h with
  | empty => exact ⟨[],by simp [Lattice.cost]⟩
  | @cons x y L l S h hy hl ih =>
    obtain ⟨w,rfl,hn,hc⟩ := ih
    refine ⟨y::w,by simp,List.nodup_cons.mpr ⟨by simpa using hy,hn⟩,?_⟩
    have hd : distance x y ≤ Lattice.step x y := by
      unfold distance Lattice.step
      omega
    exact (Nat.add_le_add hd hc).trans hl

theorem maximum_list {f g : Point → ℝ} (h : ∀ y, f y ≤ g y) (hn : ∀ y, 0 ≤ g y) :
    maximum S z L f ≤ bestList z L 1 g := by
  apply maximum_le
  intro T _ ht
  obtain ⟨w,rfl,hw,hv⟩ := as_list ht
  have ha : Valid z L 1 w := ⟨hv,List.nodup_iff_count_le_one.mp hw⟩
  apply (Finset.sum_le_sum (fun y _ => h y)).trans
  rw [List.sum_toFinset _ hw]
  exact ha.le_bestList hn

def capped (c : Setup) (P : ℕ) (A : ℝ) (z : Point) (ω : Inputs) :=
  min (c.light P z ω) A

abbrev Color (P : ℕ) := Lattice.Class (2*Junction.radius P)

theorem capped_range (c : Setup) (P : ℕ) (A : ℝ) :
    RangeBound (inputs c.Λ) (capped c P A) (2*Junction.radius P) := by
  intro S hS
  exact iIndepFun.comp (c.light_range P S hS) (fun _ => (fun x : ℝ => min x A))
    (fun _ => measurable_id.min measurable_const)

theorem capped_measurable (c : Setup) (P : ℕ) (A : ℝ) (z : Point) :
    Measurable (capped c P A z) := (c.light_measurable P z).min measurable_const

theorem capped_bound (c : Setup) (P : ℕ) (hA : 0 ≤ A) (z : Point) (ω : Inputs) :
    capped c P A z ω ∈ Set.Icc 0 A :=
  ⟨le_min (c.light_nonneg _ _ _) hA,min_le_right _ _⟩

theorem class_failure (c : Setup) (i : Color P) (z : Point) (L : ℕ) (hA : 0 ≤ A) :
    (inputs c.Λ).real {ω | (listBound P+1)*(L+1) < classWeight (capped c P A) i z L ω} ≤
      A^2/(L+1) := by
  let W := classWeight (capped c P A) i z L
  have hm := capped_measurable c P A
  have hb := capped_bound c P hA
  have hi : MemLp W 2 (inputs c.Λ) := classWeight_memLp hm hb i z L
  have hv : Var[W; inputs c.Λ] ≤ (L+1)*A^2 :=
    ((capped_range c P A).sublattice (ball z L) i).variance_maximum (fun y _ => hm y)
      hA (fun y _ => hb y) z L
  obtain ⟨hl,he⟩ := c.light_list P z L
  have he' : ∫ ω, W ω ∂inputs c.Λ ≤ listBound P*(L+1) := by
    refine (integral_mono (hi.integrable (by norm_num)) hl ?_).trans he
    intro ω
    exact maximum_list (fun y => min_le_left _ _) (fun y => c.light_nonneg _ _ _)
  have hL : (0:ℝ) < L+1 := by positivity
  apply le_trans _ ((Realize.chebyshev hi hL).trans
    ((div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq (show
      ((L:ℝ)+1)*A^2/((L:ℝ)+1)^2 = A^2/(L+1) by field_simp)))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  change (listBound P+1)*(L+1) < W ω at hω
  exact (show (L:ℝ)+1 ≤ W ω-∫ ω, W ω ∂inputs c.Λ by linarith only [hω,he']).trans
    (le_abs_self _)

def capBound (P : ℕ) : ℝ := Fintype.card (Color P)*(listBound P+1)

theorem capBound_nonneg (P : ℕ) : 0 ≤ capBound P := by
  have := listBound_pos P
  unfold capBound
  positivity

theorem capped_failure (c : Setup) (P : ℕ) (z : Point) (L : ℕ) (hA : 0 ≤ A) :
    (inputs c.Λ).real {ω | capBound P*(L+1) <
      maximum (ball z L) z L (fun y => capped c P A y ω)} ≤
      Fintype.card (Color P)*(A^2/(L+1)) := by
  let E (i : Color P) := {ω | (listBound P+1)*(L+1) < classWeight (capped c P A) i z L ω}
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_iUnion_fintype_le E).trans ?_)
  · intro ω hω
    by_contra he
    have h : ∀ i : Color P, classWeight (capped c P A) i z L ω ≤ (listBound P+1)*(L+1) :=
      fun i => le_of_not_gt (fun hi => he (Set.mem_iUnion.mpr ⟨i,hi⟩))
    apply (show capBound P*(L+1) < _ from hω).not_ge
    apply (split_classes (residue (2*Junction.radius P)) _ _ _ _).trans
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,capBound,mul_assoc,classWeight,sites] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => class_failure c (P := P) i z L hA)

end
end KPZ.Lower
