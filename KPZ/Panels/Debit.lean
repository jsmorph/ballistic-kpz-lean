module

public import KPZ.Panels.Contacts

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

def debit (c : Setup) (X : ℤ → ℤ) (ω : Inputs) (a : Marked) :=
  toVertex c.Λ ω.1 X 0 a.point / c.β - a.value

def index (c : Setup) (a : Marked) := (c.row a.point).toNat

def Active (c : Setup) (P : ℕ) (ω : Inputs) (X : ℤ → ℤ) (N : ℕ) (a : Marked) :=
  Touch c P ω X a ∧ 0 ≤ a.point.height ∧ a.point.height ≤ 2*layer c N

def bare (X : ℤ → ℤ) (t : ℤ) : Marked := ⟨pointAt X t,0⟩

variable {c : Setup} {X : ℤ → ℤ} {J P N : ℕ} {ω : Inputs} {a b : Marked}

theorem debit_start (c : Setup) (X : ℤ → ℤ) (ω : Inputs) :
    debit c X ω (bare X 0) = 0 := by
  simp [debit,bare,pointAt,toVertex_start]

theorem debit_end (c : Setup) (X : ℤ → ℤ) (ω : Inputs) (N : ℕ) :
    debit c X ω (bare X (layer c N)) = payment c X N ω := by
  simp [debit,bare,pointAt,toVertex,after,overhead,payment,layer]
  rw [← Nat.cast_mul,Int.toNat_natCast]

theorem debit_follows (hX : steps X) (c : Setup) (ω : Inputs)
    (ha : Through X a.point) (hb : Through X b.point)
    (h₀ : 0 ≤ a.point.height) (ht : a.point.height ≤ b.point.height) :
    ∃ w, c.Follows ω a b (debit c X ω b-debit c X ω a) w ∧
      ∀ u ∈ a.point::w, Through X u := by
  obtain ⟨r,w,hw,hr,hp⟩ := ha.along hb c.Λ ω.1 hX (j := 0) (by omega) ht
  refine ⟨_,⟨_,hw,?_⟩,hp⟩
  rw [Setup.cost,Setup.corrected,hr,sub_div,debit,debit]
  ring

theorem row_zero (c : Setup) : moment c 0 = 0 := by simpa using moment_period c 0

theorem row_nonnegative (c : Setup) {v : Vertex} (h : 0 ≤ v.height) : 0 ≤ c.row v :=
  (row_zero c).symm.trans_le (c.row_mono (u := .site 0 0) (by change 2*0 ≤ v.height; omega))

theorem row_end (c : Setup) {v : Vertex} (h : v.height ≤ 2*layer c N) : c.row v ≤ N :=
  (c.row_mono (v := .site (layer c N) 0) h).trans_eq (moment_layer c N)

theorem height_start {v : Vertex} (h : 0 ≤ c.row v) : 0 ≤ v.height :=
  (mul_nonneg h c.denom_pos.le).trans (c.row_lower _)

theorem height_end {v : Vertex} (h : c.row v < N) : v.height ≤ 2*layer c N :=
  (c.height_lt (v := .site (layer c N) 0) (h.trans_eq (moment_layer c N).symm)).le

theorem Active.row (h : Active c P ω X N a) : (index c a : ℤ) = c.row a.point :=
  Int.toNat_of_nonneg (row_nonnegative _ h.2.1)

theorem Active.le (h : Active c P ω X N a) : index c a ≤ N :=
  Int.toNat_le.mpr (row_end _ h.2.2)

theorem Active.inside (h : Active c P ω X N a) :
    0 ≤ before a.point ∧ before a.point ≤ layer c N := by
  have := before_bounds a.point
  have := h.2.1
  have := h.2.2
  omega

theorem index_le (c : Setup) (h : a.point.height ≤ b.point.height) :
    index c a ≤ index c b := Int.toNat_le_toNat (c.row_mono h)

theorem index_lt (h : Active c P ω X N a) (h' : Active c P ω X N b)
    (hi : index c a < index c b) : a.point.height < b.point.height := by
  apply c.height_lt
  rw [← h.row,← h'.row]
  exact_mod_cast hi

theorem contact_bounded (c : Setup) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ P ω a, Contact c P ω a → |a.value| ≤ M := by
  obtain ⟨m,hm⟩ := c.nodeValue_bounded
  obtain ⟨n,hn⟩ := c.value_bounded
  refine ⟨max m n,((abs_nonneg _).trans (hm 0 0 default)).trans (le_max_left _ _),?_⟩
  rintro P ω a ⟨z,rfl|⟨s,ho,_,ha⟩⟩
  · exact (hm P z ω).trans (le_max_left _ _)
  have he := congrArg Marked.value ha
  rw [he]
  exact (hn _ _ _ _ ho).trans (le_max_right _ _)

def physicalRate (c : Setup) :=
  2*c.f.layers*(|Penalty.v c.Λ*(tau c.Λ:ℝ)|+c.Λ+1)/c.β

theorem physicalRate_nonneg (c : Setup) : 0 ≤ physicalRate c := by
  have := c.positive
  unfold physicalRate
  positivity

theorem debit_estimate (hX : steps X) (c : Setup) (ω : Inputs)
    (ha : Through X a.point) (hb : Through X b.point)
    (h₀ : 0 ≤ a.point.height) (ht : a.point.height ≤ b.point.height) :
    |debit c X ω b-debit c X ω a| ≤
      physicalRate c * ((c.row b.point:ℝ)+1-c.row a.point) + |b.value| + |a.value| := by
  obtain ⟨_,⟨r,hr,hq⟩,_⟩ := debit_follows hX c ω (a := a) (b := b) ha hb h₀ ht
  rw [← hq,Setup.cost,Setup.corrected]
  apply (abs_add_le _ _).trans
  apply add_le_add _ le_rfl
  apply (abs_sub _ _).trans
  apply add_le_add _ le_rfl
  have he : (b.point.height:ℝ)-a.point.height ≤
      ((c.row b.point:ℝ)+1-c.row a.point)*(2*c.f.layers) := by
    exact_mod_cast (show b.point.height-a.point.height ≤
      (c.row b.point+1-c.row a.point)*(2*(c.f.layers:ℤ)) by
        rw [sub_mul]
        exact sub_le_sub (c.row_upper _).le (c.row_lower _))
  rw [abs_div,abs_of_pos c.positive]
  apply (div_le_div_of_nonneg_right (physical_bound hr) c.positive.le).trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ |Penalty.v c.Λ*(tau c.Λ:ℝ)|+c.Λ+1)) c.positive.le).trans_eq
  unfold physicalRate
  ring

theorem debit_boundary (c : Setup) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ X P ω N a, steps X → Active c P ω X N a →
      |debit c X ω a| ≤ D*(index c a+1) ∧
      |payment c X N ω-debit c X ω a| ≤ D*((N:ℝ)+1-index c a) := by
  obtain ⟨M,hm,hM⟩ := contact_bounded c
  have ht := physicalRate_nonneg c
  refine ⟨physicalRate c+M,by positivity,?_⟩
  intro X P ω N a hx ha
  have hv := hM P ω a ha.1.1
  have hr : (c.row a.point:ℝ) = index c a := by exact_mod_cast ha.row.symm
  have hn : (index c a:ℝ) ≤ N := by exact_mod_cast ha.le
  constructor
  · have h := debit_estimate hx c ω (a := bare X 0) (b := a) rfl ha.1.2
      (by simp [bare,pointAt,Vertex.height]) (by simpa [bare,pointAt,Vertex.height] using ha.2.1)
    rw [debit_start,sub_zero,hr,show c.row (bare X 0).point = 0 from row_zero c] at h
    simp only [bare,abs_zero,Int.cast_zero] at h
    linarith only [h,hv,mul_nonneg hm (Nat.cast_nonneg (α := ℝ) (index c a))]
  · have h := debit_estimate hx c ω (a := a) (b := bare X (layer c N))
      ha.1.2 rfl ha.2.1 ha.2.2
    rw [debit_end,hr,show c.row (bare X (layer c N)).point = N from moment_layer c N] at h
    simp only [bare,abs_zero,Int.cast_natCast] at h
    linarith only [h,hv,mul_le_mul_of_nonneg_left hn hm]

end
end KPZ.Panels
