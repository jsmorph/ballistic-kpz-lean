module

public import KPZ.Narrow.Grid
public import KPZ.Savings.Pack

@[expose] public section

namespace KPZ.Narrow

open MeasureTheory Set Filter Penalty Road Local Junction KPZ.Lattice
open scoped Classical
noncomputable section

variable {x y z : Point} {f : Point → ℝ} {w : List Point}
  {c : Setup} {J P T : ℕ} {ω : Inputs} {K A : ℝ}

namespace Grid

variable (g : Grid)

def inside (x : Point) : Point := Savings.pack g.stretch (x.1%g.q,x.2%g.q)

def unitSite (x : Point) : Point :=
  ((g.block x).1*(span g.m*g.r:ℕ) + 16*((g.m:ℤ)*g.q) + (g.inside x).1,
   (g.block x).2*g.r + (g.inside x).2)

def site (x : Point) := Panels.scalePoint g.ρ (g.unitSite x)

theorem inside_bounds (x : Point) :
    0 ≤ (g.inside x).1 ∧ (g.inside x).1 < (g.m:ℤ)*g.q ∧
    0 ≤ (g.inside x).2 ∧ (g.inside x).2 < g.r := by
  have hq : (0:ℤ) < g.q := by exact_mod_cast g.q_pos
  have hm : (0:ℤ) < g.m := by exact_mod_cast g.stretch
  have hx := Int.emod_nonneg x.1 hq.ne'
  have hy := Int.emod_nonneg x.2 hq.ne'
  have hh := Int.emod_nonneg (x.2%g.q) hm.ne'
  change 0 ≤ x.2%g.q%g.m + (g.m:ℤ)*(x.1%g.q) ∧
    x.2%g.q%g.m + (g.m:ℤ)*(x.1%g.q) < (g.m:ℤ)*g.q ∧
    0 ≤ x.2%g.q/g.m ∧ x.2%g.q/g.m < g.r
  refine ⟨add_nonneg hh (mul_nonneg hm.le hx),?_,Int.ediv_nonneg hy hm.le,?_⟩
  · have h := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt
      (Int.emod_lt_of_pos x.1 hq)) hm.le
    rw [mul_add,mul_one] at h
    have := Int.emod_lt_of_pos (x.2%g.q) hm
    omega
  · rw [Int.ediv_lt_iff_lt_mul hm,mul_comm,← Nat.cast_mul]
    exact Int.emod_lt_of_pos _ hq

theorem site_eq (x : Point) :
    g.site x = ((g.base (g.block x)).1 + 16*((g.m:ℤ)*g.m*g.a) + (g.inside x).1*g.ρ,
                (g.base (g.block x)).2 + (g.inside x).2*g.ρ) := by
  simp only [site,Panels.scalePoint,unitSite,base,Access.anchor,b,a,q,Nat.cast_mul]
  congr 1 <;> ring

def Middle (g : Grid) (z x : Point) :=
  (g.base z).1 + 4*g.a ≤ x.1 ∧ x.1 + 4*g.a ≤ (g.base z).1 + g.b ∧
  (g.base z).2 ≤ x.2 ∧ x.2 < (g.base z).2 + g.a

theorem site_middle (x : Point) : g.Middle (g.block x) (g.site x) := by
  have hr : (0:ℤ) < g.ρ := by exact_mod_cast g.space
  obtain ⟨hi,hi',hj,hj'⟩ := g.inside_bounds x
  have he : (g.m:ℤ)*g.q*g.ρ = (g.m:ℤ)*g.m*g.a := by
    simp only [a,q,Nat.cast_mul]; ring
  have he' : (g.r:ℤ)*g.ρ = g.a := by rw [a,Nat.cast_mul,mul_comm]
  have ht := mul_lt_mul_of_pos_right hi' hr
  have ht' := mul_lt_mul_of_pos_right hj' hr
  rw [he] at ht
  rw [he'] at ht'
  have hb := g.even
  rw [mul_assoc 32] at hb
  have := g.aspect
  have := mul_nonneg hi hr.le
  have := mul_nonneg hj hr.le
  rw [Middle,g.site_eq]
  dsimp only
  omega

theorem Middle.recover {g : Grid} (h : g.Middle z x) :
    (x.1/g.b,x.2/g.a) = z := by
  have ha := g.a_pos
  have hb := g.aspect
  simp only [Middle,base,Access.anchor] at h
  apply Prod.ext
  · exact (Int.ediv_eq_iff_of_pos (show (0:ℤ) < g.b by omega)).mpr (by omega)
  · exact (Int.ediv_eq_iff_of_pos (show (0:ℤ) < g.a by omega)).mpr ⟨h.2.2.1,h.2.2.2⟩

theorem site_injective : Function.Injective g.site := by
  intro x y h
  have he : g.block x = g.block y := by
    have hx := g.site_middle x
    rw [h] at hx
    exact hx.recover.symm.trans (g.site_middle y).recover
  rw [g.site_eq,g.site_eq,he,Prod.mk.injEq] at h
  have hr : (g.ρ:ℤ) ≠ 0 := by exact_mod_cast g.space.ne'
  have h₁ : g.inside x = g.inside y := Prod.ext
    (mul_right_cancel₀ hr (add_left_cancel h.1))
    (mul_right_cancel₀ hr (add_left_cancel h.2))
  have h₂ := (Savings.pack g.stretch).injective h₁
  simp only [block,Prod.mk.injEq] at he
  simp only [Prod.mk.injEq] at h₂
  have he₂ : x.2/g.q = y.2/g.q := by omega
  apply Prod.ext
  · simpa only [h₂.1,he.2,Int.emod_add_mul_ediv] using
      (Int.emod_add_mul_ediv x.1 g.q).symm
  · simpa only [h₂.2,he₂,Int.emod_add_mul_ediv] using
      (Int.emod_add_mul_ediv x.2 g.q).symm

theorem site_gap (h : x ≠ y) : g.ρ ≤ distance (g.site x) (g.site y) := by
  rw [site,site,Panels.scale_distance]
  apply Nat.le_mul_of_pos_left
  by_contra! he
  apply h
  apply g.site_injective
  apply congrArg (Panels.scalePoint g.ρ)
  unfold distance at he
  apply Prod.ext <;> omega

theorem Middle.near {g : Grid} (h : g.Middle z x) : x ∈ ball (g.base z) g.b := by
  have := g.aspect
  unfold Middle at h
  rw [mem_ball]
  unfold distance
  omega

theorem Middle.access {g : Grid} (hx : g.Middle z x) (hy : Next z y) (hj : J ≤ g.a)
    (ht : T ≤ g.a) :
    Slow J (g.base z) (past T x) ∧ Slow J (future T x) (g.base y) := by
  have hh := mul_le_mul_of_nonneg_right
    (by unfold Next at hy; omega : y.2-z.2 ≤ 1) (Int.natCast_nonneg g.a)
  have hl := mul_nonneg (sub_nonneg.mpr hy.2.1) (Int.natCast_nonneg g.a)
  rw [one_mul] at hh
  rw [sub_mul] at hh hl
  simp only [Middle,base,Access.anchor] at hx
  simp only [Slow,past,future,base,Access.anchor,hy.1,add_mul,one_mul]
  have h : |x.2-z.2*g.a| ≤ g.a := by rw [abs_le]; omega
  have h' : |y.2*g.a-x.2| ≤ g.a := by rw [abs_le]; omega
  omega

theorem block_later (hx : x.1 ≤ y.1) (hy : x.2 ≤ y.2) : Later (g.block x) (g.block y) := by
  have hq : (0:ℤ) < g.q := by exact_mod_cast g.q_pos
  have := Int.ediv_le_ediv hq hx
  have := Int.ediv_le_ediv hq hy
  unfold Later block
  dsimp
  omega

theorem block_follows (hx : x.1 ≤ y.1) (hy : x.2 ≤ y.2) (hd : g.q < distance x y) :
    Follows (g.block x) (g.block y) := by
  have hq : (0:ℤ) < g.q := by exact_mod_cast g.q_pos
  have h₁ := Int.ediv_le_ediv hq hx
  have h₂ := Int.ediv_le_ediv hq hy
  refine ⟨g.block_later hx hy,?_⟩
  simp only [block]
  by_contra! hh
  have he₁ : x.1/g.q = y.1/g.q := by omega
  have he₂ : x.2/g.q = y.2/g.q := by omega
  have := (Int.ediv_eq_iff_of_pos hq).mp he₁
  have := (Int.ediv_eq_iff_of_pos hq).mp he₂
  have := (Int.ediv_eq_iff_of_pos hq).mp (rfl : y.1/g.q = y.1/g.q)
  have := (Int.ediv_eq_iff_of_pos hq).mp (rfl : y.2/g.q = y.2/g.q)
  unfold distance at hd
  omega

end Grid

end
end KPZ.Narrow
