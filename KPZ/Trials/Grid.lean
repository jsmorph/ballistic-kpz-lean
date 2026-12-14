module

public import KPZ.Trials.Area

@[expose] public section

namespace KPZ.Trials

open MeasureTheory Filter Set Penalty Road Local Junction Tests Activation
open scoped Classical
noncomputable section

variable {c : Setup} {J P T D R r t k m : ℕ} {ω : Inputs} {x y z : Point} {a b u v : ℝ}

variable {F : Filter ℕ} {C : ℕ → Setup} {p : ℝ}
variable {w : Fin k → Point} {H : ℕ}
variable {j : ℤ} {ε s s' : ℝ}
variable {L : ℕ}

variable {d K : ℕ} {α : ℝ}

def coord (R : ℕ) (u : ℝ) (i : Fin d) : ℤ := ⌊u⌋ + (R:ℤ)*i.val

def grid (R t : ℕ) (j : ℤ) (i : Fin k) (n : Fin (d*d)) : Point :=
  let q := (finProdFinEquiv (m := d) (n := d)).symm n
  (coord R (slot i*t) q.1,coord R (slot i*j) q.2)

def density (R K : ℕ) (ε : ℝ) := ε / ((R:ℝ)*K)

theorem density_pos (hR : 0 < R) (hK : 0 < K) (he : 0 < ε) : 0 < density R K ε := by
  unfold density; positivity

theorem coord_close (hR : 0 < R) (hK : 0 < K) (he : 0 < ε)
    (hr : r ≤ K*t) (ht : 1 ≤ ε*t) (u : ℝ) (i : Fin ⌈density R K ε*r⌉₊) :
    |(coord R u i:ℝ)-u| ≤ ε*t := by
  have hi := Nat.lt_ceil.mp i.isLt
  have hx := mul_le_mul_of_nonneg_left hi.le (Nat.cast_nonneg (α := ℝ) R)
  have hr' : (r:ℝ) ≤ K*t := by exact_mod_cast hr
  have hp := mul_le_mul_of_nonneg_left hr' (density_pos hR hK he).le
  have hq : (R:ℝ)*(i.val:ℝ) ≤ ε*t :=
    (hx.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg R))).trans_eq (by
      unfold density; field_simp)
  rw [coord,abs_le]
  push_cast
  constructor <;> linarith only [hq,Int.floor_le u,Int.lt_floor_add_one u,ht,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (Nat.cast_nonneg (α := ℝ) i.val)]

theorem grid_close (hR : 0 < R) (hK : 0 < K) (he : 0 < ε)
    (hr : r ≤ K*t) (ht : 1 ≤ ε*t) (j : ℤ) (i : Fin k)
    (n : Fin (⌈density R K ε*r⌉₊ * ⌈density R K ε*r⌉₊)) :
    Close ε t j (slot i) (grid (d := ⌈density R K ε*r⌉₊) R t j i n) :=
  ⟨coord_close hR hK he hr ht _ _,coord_close hR hK he hr ht _ _⟩

theorem grid_distinct (h : H < R) (t : ℕ) (j : ℤ) (i : Fin k) {n n' : Fin (d*d)}
    (he : Lattice.distance (grid (d := d) R t j i n) (grid (d := d) R t j i n') ≤ H) :
    n = n' := by
  obtain ⟨ht,hx⟩ := distance_bounds.mp he
  simp only [grid,coord] at ht hx
  apply (finProdFinEquiv (m := d) (n := d)).symm.injective
  exact (Prod.ext (Fin.ext (Int.ofNat_inj.mp (distinct_multiple h ht)))
    (Fin.ext (Int.ofNat_inj.mp (distinct_multiple h hx)))).symm

theorem grid_size (ha : 0 < α) (hr : 0 < r) :
    α^2 * (r:ℝ)^2 ≤ (↑(⌈α*r⌉₊ * ⌈α*r⌉₊):ℝ) ∧
      (↑(⌈α*r⌉₊ * ⌈α*r⌉₊):ℝ) ≤ (α+1)^2 * r^2 := by
  rw [Nat.cast_mul,← sq,← mul_pow,← mul_pow]
  have h₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h₂ := Nat.ceil_lt_add_one (by positivity : 0 ≤ α*(r:ℝ))
  exact ⟨pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _,
    pow_le_pow_left₀ (by positivity) (by linarith) _⟩

theorem time_separation (h : Course b m D w y) (hd : H < 2*D) {i j : Fin k} (hne : i ≠ j) :
    H < Lattice.distance (w i) (w j) := by
  by_contra! he
  have h₁ := abs_le.mp (distance_bounds.mp he).1
  rcases lt_or_gt_of_ne hne with hij|hij
  · have := h.spaced hij
    omega
  have := h.spaced hij
  omega

theorem full_separation {g : Fin k → Fin m → Point} (hd : H < 2*D)
    (hs : ∀ i n n', Lattice.distance (g i n) (g i n') ≤ H → n = n')
    (hc : ∀ f : Fin k → Fin m, Course b t D (fun i => g i (f i)) y) :
    Pairwise fun u v : Fin k × Fin m => H < Lattice.distance (g u.1 u.2) (g v.1 v.2) := by
  rintro ⟨i,n⟩ ⟨j,n'⟩ hn
  by_cases he : i = j
  · subst j
    exact lt_of_not_ge fun h => hn (Prod.ext rfl (hs i n n' h))
  let f (l : Fin k) := if l = i then n else n'
  simpa [f,Ne.symm he] using time_separation (hc f) hd he

end
end KPZ.Trials
