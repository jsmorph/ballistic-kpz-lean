module

public import KPZ.Tests.Repeat

@[expose] public section

namespace KPZ.Tests

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

theorem walk_sites (Λ : ℕ) (ω : Environment) {i j x y : ℤ} (h : |y-x| ≤ j-i) :
    ∃ q p, Walk Λ ω (.site i x) (.site j y) q p := by
  have h₁ := abs_le.mp h
  have h₂ : (y-x).natAbs ≤ (j-i).toNat := by omega
  obtain ⟨p,hp⟩ := optimal_walk Λ ω i h₂
  rw [show i+↑(j-i).toNat = j by omega] at hp
  exact ⟨_,p,hp⟩

theorem walk_to (Λ : ℕ) (ω : Environment) {u : Vertex} {i x : ℤ}
    (h : |(cell u).2-x| ≤ (cell u).1-i) :
    ∃ q p, Walk Λ ω (.site i x) u q p := by
  cases u with
  | site => exact walk_sites _ _ h
  | mid j y =>
    obtain ⟨q,p,hp⟩ := walk_sites Λ ω h
    exact ⟨_,_,hp.append (.cons (.enter j y y (.inl rfl)) (.nil _))⟩

theorem walk_from (Λ : ℕ) (ω : Environment) {u : Vertex} {j y : ℤ}
    (h : |y-(cell u).2|+1 ≤ j-(cell u).1) :
    ∃ q p, Walk Λ ω u (.site j y) q p := by
  cases u with
  | site i x =>
    exact walk_sites _ _ (by simp only [cell] at h; omega)
  | mid i x =>
    obtain ⟨q,p,hp⟩ := walk_sites Λ ω (i := i+1) (j := j) (x := x) (y := y)
      (by simp only [cell] at h; omega)
    exact ⟨_,_,.cons (.leave i x x (.inl rfl)) hp⟩

def padding (c : Setup) := 31007*(c.f.layers+c.f.drift.natAbs+1)

def start (c : Setup) (x : Point) : Vertex :=
  .site ((c.base x).1-padding c) (c.base x).2

def stop (c : Setup) (x : Point) : Vertex :=
  .site ((c.base x).1+padding c) (c.base x).2

def padCost (c : Setup) : ℝ :=
  4*padding c*(|v c.Λ*(tau c.Λ:ℝ)|+c.Λ+1)

def padBound (c : Setup) : ℝ :=
  2*padCost c + 2*c.β*c.nodeValue_bounded.choose

variable {c : Setup} {P : ℕ} {ω : Inputs} {x y : Point} {u : Vertex}

theorem pad_distance (hu : cell u ∈ box c.f (c.base x) 31006) :
    |(cell u).1-(c.base x).1|+|(cell u).2-(c.base x).2|+1 ≤ (padding c:ℤ) := by
  obtain ⟨ht,hx⟩ := hu
  simp only [Nat.cast_ofNat] at ht hx
  unfold padding
  omega

theorem pad_heights (hu : cell u ∈ box c.f (c.base x) 31006) :
    u.height-(start c x).height ≤ 4*(padding c:ℤ) ∧
    (stop c x).height-u.height ≤ 4*(padding c:ℤ) := by
  have h := pad_distance hu
  cases u <;> simp only [cell,start,stop,Vertex.height,abs_eq_max_neg] at h ⊢ <;> omega

theorem pad_charge {a b : Vertex} {q : ℝ} {p : List Vertex}
    (hw : Walk c.Λ ω.1 a b q p) (h : b.height-a.height ≤ 4*(padding c:ℤ)) :
    charge c.Λ a b q ≤ padCost c :=
  ((le_abs_self _).trans (physical_bound hw)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity))

theorem visit (c : Setup) (P : ℕ) (ω : Inputs) (x : Point) :
    ∃ q p, Walk c.Λ ω.1 (start c x) (c.node P x ω) q p ∧
      charge c.Λ (start c x) (c.node P x ω) q ≤ padCost c := by
  have hu := c.node_near P x ω
  have hh := pad_distance hu
  obtain ⟨q,p,hp⟩ := walk_to c.Λ ω.1 (u := c.node P x ω)
    (i := (c.base x).1-padding c) (x := (c.base x).2)
    (by rw [abs_eq_max_neg] at hh; omega)
  exact ⟨q,p,hp,pad_charge (ω := ω) hp (pad_heights hu).1⟩

theorem depart (c : Setup) (P : ℕ) (ω : Inputs) (x : Point) :
    ∃ q p, Walk c.Λ ω.1 (c.node P x ω) (stop c x) q p ∧
      charge c.Λ (c.node P x ω) (stop c x) q ≤ padCost c := by
  have hu := c.node_near P x ω
  have hh := pad_distance hu
  obtain ⟨q,p,hp⟩ := walk_from c.Λ ω.1 (u := c.node P x ω)
    (j := (c.base x).1+padding c) (y := (c.base x).2)
    (by rw [abs_sub_comm]; rw [abs_eq_max_neg] at hh; omega)
  exact ⟨q,p,hp,pad_charge (ω := ω) hp (pad_heights hu).2⟩

theorem Travel.pad {A : Set Vertex} {k : ℝ} (h : Travel c P ω x y k A) :
    ∃ q p, Walk c.Λ ω.1 (start c x) (stop c y) q p ∧
      charge c.Λ (start c x) (stop c y) q ≤ c.β*k+padBound c := by
  obtain ⟨q,p,⟨r,hw,hr⟩,hq,_⟩ := h
  obtain ⟨s,l,hs,hs'⟩ := visit c P ω x
  obtain ⟨t,m,ht,ht'⟩ := depart c P ω y
  refine ⟨_,_,(hs.append hw).append ht,?_⟩
  rw [charge_append _ _ (c.node P y ω),charge_append _ _ (c.node P x ω)]
  have hx := abs_le.mp (c.nodeValue_bounded.choose_spec P x ω)
  have hy := abs_le.mp (c.nodeValue_bounded.choose_spec P y ω)
  have hb := hr.le.trans hq
  simp only [Setup.cost,Setup.corrected,Setup.junction] at hb
  have hz := (div_le_iff₀ c.positive).mp (show
    charge c.Λ (c.node P x ω) (c.node P y ω) r / c.β ≤
      k+2*c.nodeValue_bounded.choose by linarith only [hx.1,hy.2,hb])
  unfold padBound
  linarith only [hz,hs',ht']

end
end KPZ.Tests
