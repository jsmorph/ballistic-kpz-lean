module

public import KPZ.Tests.Selector

@[expose] public section

namespace KPZ.Tests

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

def slab (c : Setup) (P T : ℕ) : Set Point :=
  {p | -((nodeRadius P:ℤ)*c.f.layers) ≤ p.1 ∧
     p.1 ≤ (T:ℤ)*c.f.layers+(nodeRadius P:ℤ)*c.f.layers}

def region (c : Setup) (P T R : ℕ) : Set Point :=
  slab c P T ∩ box c.f (c.base 0) (R*T+T+nodeRadius P)

variable {c : Setup} {P T R : ℕ} {S : Set ℤ} {ω η : Inputs} {q h : ℝ} {j : ℤ}

theorem cell_mono {a b : Vertex} (h : a.height ≤ b.height) : (cell a).1 ≤ (cell b).1 := by
  cases a <;> cases b <;> simp only [cell,Vertex.height] at h ⊢ <;> omega

theorem initial_region : box c.f (c.base 0) (nodeRadius P) ⊆ region c P T R := by
  intro p hp
  refine ⟨?_,box_mono c.drift.le (by omega) hp⟩
  have hx := abs_le.mp hp.1
  rw [c.base_zero,Prod.fst_zero,sub_zero] at hx
  exact ⟨hx.1,hx.2.trans (le_add_of_nonneg_left (by positivity))⟩

theorem final_region (hj : |j| ≤ (R:ℤ)*T) :
    box c.f (c.base (finish T j)) (nodeRadius P) ⊆ region c P T R := by
  intro p hp
  have hd : Lattice.distance 0 (finish T j) ≤ R*T+T := by
    simp only [distance_bounds,finish,Prod.fst_zero,Prod.snd_zero,sub_zero,Int.abs_natCast,
      Nat.cast_add,Nat.cast_mul]
    have := abs_nonneg j
    omega
  refine ⟨?_,box_add (c.base_near.mpr hd) hp⟩
  have hx := abs_le.mp hp.1
  simp only [Setup.base,finish] at hx
  change -((nodeRadius P:ℤ)*c.f.layers) ≤ p.1 ∧ _
  have h : 0 ≤ (T:ℤ)*c.f.layers := by positivity
  change _ ∧ p.1 ≤ (T:ℤ)*c.f.layers+(nodeRadius P:ℤ)*c.f.layers
  omega

theorem path_region {p : List Vertex} {u : Vertex} (hj : |j| ≤ (R:ℤ)*T)
    (hf : c.Follows ω (c.junction P 0 ω) (c.junction P (finish T j) ω) q p)
    (hu : u ∈ c.node P 0 ω::p) (hv : u ∈ c.square 0 (R*T)) :
    cell u ∈ region c P T R := by
  have h : 31006 ≤ nodeRadius P := by unfold nodeRadius Junction.radius; omega
  have h₁ := initial_region (R := R) (T := T)
    (box_mono c.drift.le h (c.node_near P 0 ω))
  have h₂ := final_region (c := c) hj
    (box_mono c.drift.le h (c.node_near P (finish T j) ω))
  obtain ⟨_,hw,_⟩ := hf
  obtain ⟨_,_,_,_,_,_,ha,hb⟩ := hw.split hu
  exact ⟨⟨h₁.1.1.trans (cell_mono ha.time),(cell_mono hb.time).trans h₂.1.2⟩,
    box_mono c.drift.le (by omega) (Setup.square_cell hv)⟩

theorem Feasible.transfer (hq : Feasible c P T R ω j q)
    (he : ∀ p ∈ region c P T R, Agree ω η p) : Feasible c P T R η j q := by
  obtain ⟨hj,p,hp,hv⟩ := hq
  have he' := c.junction_uses P 0 ω η (fun _ h => he _ (initial_region h))
  have he'' := c.junction_uses P (finish T j) ω η (fun _ h => he _ (final_region hj h))
  have hn : c.node P 0 ω = c.node P 0 η := congrArg Marked.point he'
  refine ⟨hj,p,?_,by rwa [← hn]⟩
  rw [← he',← he'']
  exact hp.transfer (fun u hu => he _ (path_region hj hp hu (hv _ hu)))

theorem feasible_uses (c : Setup) (P T R : ℕ) (j : ℤ) (q : ℝ) :
    Uses (region c P T R) (fun ω => Feasible c P T R ω j q) := by
  intro ω η he
  exact propext ⟨fun h => h.transfer he,fun h => h.transfer
    (fun p hp => ⟨(he p hp).1.symm,(he p hp).2.symm⟩)⟩

theorem value_uses (c : Setup) (P T R : ℕ) (S : Set ℤ) (h : ℝ) :
    Uses (region c P T R) (value c P T R S h) := by
  intro ω η he
  unfold value scores
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq,show ∀ j q, Feasible c P T R ω j q = Feasible c P T R η j q from
    fun j q => feasible_uses _ _ _ _ _ _ ω η he]

theorem chooseJ_uses (c : Setup) (P T R : ℕ) (S : Set ℤ) (h : ℝ) :
    Uses (region c P T R) (chooseJ c P T R S h) := by
  intro ω η he
  have hh : winner c P T R S h ω = winner c P T R S h η := by
    funext j
    rw [winner,winner,value_uses _ _ _ _ _ _ ω η he]
    exact congrArg (_ ∧ ·) (feasible_uses _ _ _ _ _ _ ω η he)
  rw [chooseJ,chooseJ,hh]

theorem chooseQ_uses (c : Setup) (P T R : ℕ) (S : Set ℤ) (h : ℝ) :
    Uses (region c P T R) (chooseQ c P T R S h) := by
  intro ω η he
  rw [chooseQ,chooseQ,chooseJ_uses _ _ _ _ _ _ ω η he,value_uses _ _ _ _ _ _ ω η he]

end
end KPZ.Tests
