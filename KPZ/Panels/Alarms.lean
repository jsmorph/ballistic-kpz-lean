module

public import KPZ.Panels.Indicators

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction KPZ.Lattice

def shortBox (c : Setup) (J R : ℕ) (s i : ℤ) :=
  Lower.rect c (s,i*R) (4*J) (2*R)

def failsAt (c : Setup) (J P R : ℕ) (κ K ξ : ℝ) (s i : ℤ) :=
  Lower.fails c P κ K (ξ/2*R) (shortBox c J R s i)

def alarm (c : Setup) (J P R M : ℕ) (κ K ξ q : ℝ) (x : Point) (ω : Inputs) :=
  crowded q M (fun i => failsAt c J P R κ K ξ x.1 i ω) (x.2/R)

def footprint (c : Setup) (J P R M : ℕ) (x : Point) :=
  ⋃ i ∈ rowWins (x.2/R) M, Lower.region c P (shortBox c J R x.1 i)

def reach (J P R M : ℕ) := 2*(4*J+Lower.pad P+(M+3)*R)

variable {c : Setup} {J P R M : ℕ} {s i j : ℤ} {κ K ξ q p : ℝ} {x y : Point}

theorem failsAt_measurable (c : Setup) (J P R : ℕ) (κ K ξ : ℝ) (s i : ℤ) :
    MeasurableSet {ω | failsAt c J P R κ K ξ s i ω} :=
  measurableSet_setOfPred.mpr (Lower.fails_measurable _ _ _ _ _ _)

theorem alarm_measurable (c : Setup) (J P R M : ℕ) (κ K ξ q : ℝ) (x : Point) :
    MeasurableSet {ω | alarm c J P R M κ K ξ q x ω} :=
  crowded_measurable (failsAt_measurable _ _ _ _ _ _ _ _) _ _ _

theorem alarm_uses (c : Setup) (hs : Spacing J P) (R M : ℕ) (κ K ξ q : ℝ) (x : Point) :
    Uses (footprint c J P R M x) (alarm c J P R M κ K ξ q x) := by
  intro ω η he
  unfold alarm crowded
  apply congrArg (fun t : ℝ => q*M < t)
  refine Finset.sum_congr rfl fun i hi => congrArg bit ?_
  exact Lower.fails_uses c hs κ K (ξ/2*R) (shortBox c J R x.1 i) ω η
    (fun p hp => he p (Set.mem_iUnion₂.mpr ⟨i,hi,hp⟩))

private theorem scale_gap (hr : 0 < R) (h : 8 < (j-i).natAbs) :
    i*R+9*(R:ℤ) ≤ j*R ∨ j*R+9*(R:ℤ) ≤ i*R := by
  have hp : 0 ≤ (R:ℤ) := by omega
  rcases (show i+9 ≤ j ∨ j+9 ≤ i by omega) with h|h
  · left
    simpa only [add_mul] using mul_le_mul_of_nonneg_right h hp
  · right
    simpa only [add_mul] using mul_le_mul_of_nonneg_right h hp

theorem row_disjoint (c : Setup) (hR : Lower.pad P ≤ R) (s : ℤ) (h : 8 < (j-i).natAbs) :
    Disjoint (Lower.region c P (shortBox c J R s i))
      (Lower.region c P (shortBox c J R s j)) := by
  have hr : 0 < R := by unfold Lower.pad at hR; omega
  have := scale_gap hr h
  apply Lower.region_disjoint
  intro u hu v hv
  by_contra! he
  have ht := (distance_bounds.mp he).2
  simp only [shortBox,Lower.rect,Set.mem_ofPred_eq,abs_le,Setup.tile] at hu hv ht
  omega

theorem alarm_prob (hs : Spacing J P) (hR : Lower.pad P ≤ R) {n : ℕ}
    (hp : ∀ s i, (inputs c.Λ).real {ω | failsAt c J P R κ K ξ s i ω} ≤ p)
    (hn : 9*(n:ℝ) ≤ q*M) (x : Point) :
    (inputs c.Λ).real {ω | alarm c J P R M κ K ξ q x ω} ≤ 2^M*p^n :=
  crowded_prob (failsAt_measurable _ _ _ _ _ _ _ x.1)
    (fun _ => Lower.fails_uses _ hs _ _ _ _) (fun _ _ => row_disjoint _ hR x.1)
    (hp x.1) hn _

theorem within_footprint (c : Setup) (J : ℕ) (hr : 0 < R) {u : Vertex}
    (hi : i ∈ rowWins (x.2/R) M) (hu : u ∈ shortBox c J R x.1 i) :
    distance x (c.tile u) ≤ 4*J+(M+3)*R := by
  have hp : 0 < (R:ℤ) := by omega
  have hl := Int.ediv_mul_le x.2 hp.ne'
  have hh := Int.lt_ediv_add_one_mul_self x.2 hp
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
  have h₃ := mul_le_mul_of_nonneg_right h₁ hp.le
  have h₄ := mul_le_mul_of_nonneg_right h₂ hp.le
  rw [distance_bounds]
  simp only [shortBox,Lower.rect,Set.mem_ofPred_eq,abs_le,Setup.tile,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat,add_mul,sub_mul,one_mul] at hu h₄ hh ⊢
  have := Int.mul_nonneg (Int.natCast_nonneg M) hp.le
  omega

theorem footprint_disjoint (c : Setup) (hr : 0 < R) (h : reach J P R M < distance x y) :
    Disjoint (footprint c J P R M x) (footprint c J P R M y) := by
  rw [Set.disjoint_left]
  intro p hp hq
  obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.mp hp
  obtain ⟨j,hj,hq⟩ := Set.mem_iUnion₂.mp hq
  suffices Disjoint (Lower.region c P (shortBox c J R x.1 i))
      (Lower.region c P (shortBox c J R y.1 j)) from Set.disjoint_left.mp this hp hq
  apply Lower.region_disjoint
  intro u hu v hv
  by_contra! he
  have hx := within_footprint c J hr hi hu
  have hy := within_footprint c J hr hj hv
  rw [distance_symm] at hy
  have := distance_add (distance_add hx he) hy
  unfold reach at h
  omega

theorem alarm_range (c : Setup) (hs : Spacing J P) (hr : 0 < R) (M : ℕ) (κ K ξ q : ℝ) :
    RangeBound (inputs c.Λ) (fun x ω => bit (alarm c J P R M κ K ξ q x ω))
      (reach J P R M) :=
  bit_range (alarm_measurable _ _ _ _ _ _ _ _ _) (alarm_uses c hs _ _ _ _ _ _)
    (fun _ _ => footprint_disjoint c hr) _

end
end KPZ.Panels
