module

public import KPZ.Lower.Pair

@[expose] public section

namespace KPZ.Lower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Junction Tests Hull Realize

variable {B G : ℕ} {z x y a b : Point} {c : Setup} {v : Vertex}

def scale (z : Point) (G : ℕ) (i : Point) : Point := (z.1+i.1*G,z.2+i.2*G)

def size (B : ℕ) := 4*B+100

def offset (G : ℕ) := 12*G

theorem grid_coordinate {p q : ℤ} (hG : 0 < G) (h : |p-q| ≤ (B:ℤ)*G) :
    ∃ i : ℤ, |i| ≤ B ∧ |p-(q+i*G)| ≤ (G:ℤ) := by
  have hg : (0:ℤ) < G := by omega
  refine ⟨(p-q)/G,?_,?_⟩
  · rw [abs_le,Int.le_ediv_iff_mul_le hg,Int.ediv_le_iff_le_mul hg,neg_mul]
    rw [abs_le] at h
    omega
  have h₁ := Int.ediv_mul_le (p-q) hg.ne'
  have h₂ := Int.lt_ediv_add_one_mul_self (p-q) hg
  rw [add_mul,one_mul] at h₂
  rw [abs_le]
  omega

theorem grid_cover (hG : 0 < G) (h : Lattice.distance z x ≤ B*G) :
    ∃ i ∈ Lattice.ball 0 B, Lattice.distance (scale z G i) x ≤ G := by
  rw [distance_bounds,Nat.cast_mul] at h
  obtain ⟨i,hi,hi'⟩ := grid_coordinate hG h.1
  obtain ⟨j,hj,hj'⟩ := grid_coordinate hG h.2
  refine ⟨(i,j),?_,distance_bounds.mpr ⟨hi',hj'⟩⟩
  simpa only [mem_ball,distance_bounds,Prod.fst_zero,Prod.snd_zero,sub_zero] using And.intro hi hj

theorem grid_center (hx : Lattice.distance z a ≤ B*G) (hy : Lattice.distance x a ≤ G) :
    Lattice.distance z x ≤ B*G+G := by
  rw [distance_symm] at hy
  exact distance_add hx hy

theorem grid_gap (ha : Lattice.distance x a ≤ G) (hb : Lattice.distance y b ≤ G)
    (ht : a.1 ≤ b.1) : G ≤ span (past (offset G) x) (future (offset G) y) := by
  rw [distance_bounds,abs_le,abs_le] at ha hb
  simp only [span,past,future,offset,Nat.cast_mul,Nat.cast_ofNat]
  omega

theorem grid_span (hx : Lattice.distance z x ≤ B*G+G) (hy : Lattice.distance z y ≤ B*G+G) :
    Lattice.distance (past (offset G) x) (future (offset G) y) ≤ size B * G := by
  have hx' := past_near (offset G) x
  rw [distance_symm] at hx' hx
  have h := distance_add (distance_add hx' hx) (distance_add hy (future_near (offset G) y))
  apply h.trans
  unfold size offset
  rw [add_mul,mul_assoc]
  omega

theorem span_le (x y : Point) : span x y ≤ Lattice.distance x y := by
  have h := (distance_bounds.mp (le_refl (Lattice.distance x y))).1
  rw [abs_le] at h
  unfold span
  omega

theorem grid_radius (hG : 0 < G) (hx : Lattice.distance z x ≤ B*G+G)
    (hy : Lattice.distance z y ≤ B*G+G) (hv : v ∈ c.square y (2*offset G)) :
    v ∈ c.square (past (offset G) x) (size B * G) := by
  have hx' := past_near (offset G) x
  rw [distance_symm] at hx' hx
  have h := distance_add (distance_add hx' hx) (distance_add hy (Setup.square_tile hv))
  apply Setup.square_mono _ (c.around_square _ _ h)
  unfold size offset
  rw [add_mul (4*B),mul_assoc 4]
  omega

theorem grid_box (hG : 0 < G) (hx : Lattice.distance z x ≤ B*G+G)
    (hv : v ∈ c.around z (B*G)) :
    v ∈ c.square (past (offset G) x) (size B * G) := by
  have hx' := past_near (offset G) x
  rw [distance_symm] at hx' hx
  have h := distance_add (distance_add hx' hx) (show Lattice.distance z (c.tile v) ≤ B*G from hv)
  apply Setup.square_mono _ (c.around_square _ _ h)
  unfold size offset
  rw [add_mul (4*B),mul_assoc 4]
  omega

end
end KPZ.Lower
