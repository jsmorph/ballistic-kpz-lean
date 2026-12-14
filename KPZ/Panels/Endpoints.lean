module

public import KPZ.Panels.GridPass

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

variable {c : Setup} {X : ℤ → ℤ} {P N r : ℕ} {ω : Inputs} {a b : Marked}

def displacement (c : Setup) (X : ℤ → ℤ) (N : ℕ) :=
  (atRow c X N:ℝ)-atRow c X 0

theorem start_column (hx : steps X) (ha : Active c P ω X N a)
    (hr : index c a ≤ r) :
    |(c.column a.point:ℝ)-atRow c X 0| ≤ 1+((r:ℝ)+1)*c.f.layers := by
  have he := abs_le.mp (distance_steps (col_steps c hx) ha.inside.1)
  have ht := before_layer (c := c) (v := a.point) (j := r+1)
    (by rw [← ha.row]; omega)
  have hn := abs_le.mp (col_near c ha.1.2)
  have hh : atRow c X 0 = colPath c X 0 := by simp [atRow,layer,colPath]
  rw [hh]
  unfold layer at ht
  exact_mod_cast (show |c.column a.point-colPath c X 0| ≤ 1 + ((r:ℤ)+1)*c.f.layers by
    rw [abs_le]
    push_cast at ht
    omega)

theorem end_column (hx : steps X) (ha : Active c P ω X N a)
    (hr : N ≤ index c a+r) :
    |(atRow c X N:ℝ)-c.column a.point| ≤ 1+((r:ℝ)+1)*c.f.layers := by
  have he := abs_le.mp (distance_steps (col_steps c hx) ha.inside.2)
  have ht := after_layer ha.row.le
  have hn := abs_le.mp (col_near c ha.1.2)
  have hv : layer c N ≤ layer c (index c a) + r*c.f.layers := by
    have hu := (layer_mono c).monotone hr
    rw [layer,layer,Nat.cast_add,add_mul] at hu
    exact hu
  change |(colPath c X (layer c N):ℝ)-c.column a.point| ≤ _
  exact_mod_cast (show |colPath c X (layer c N)-c.column a.point| ≤ 1 + ((r:ℤ)+1)*c.f.layers by
    rw [abs_le,add_mul,one_mul]
    omega)

theorem endpoint_space (hx : steps X) (ha : Active c P ω X N a) (hb : Active c P ω X N b)
    (hr : index c a ≤ r) (hs : N ≤ index c b+r) :
    |displacement c X N - ((c.column b.point:ℝ)-c.column a.point)| ≤
      (2+2*c.f.layers)*((r:ℝ)+1) := by
  have h₁ := abs_le.mp (start_column hx ha hr)
  have h₂ := abs_le.mp (end_column hx hb hs)
  unfold displacement
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,Nat.cast_nonneg (α := ℝ) r]

theorem endpoint_time (ha : Active c P ω X N a) (hb : Active c P ω X N b)
    (hr : index c a ≤ r) (hs : N ≤ index c b+r) :
    |(N:ℝ)-((index c b:ℝ)-index c a)| ≤ 2*((r:ℝ)+1) := by
  have h₁ : (index c a:ℝ) ≤ r := by exact_mod_cast hr
  have h₂ : (N:ℝ) ≤ index c b+r := by exact_mod_cast hs
  have h₃ : (index c b:ℝ) ≤ N := by exact_mod_cast hb.le
  have := ha.le
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (index c a),Nat.cast_nonneg (α := ℝ) r]

theorem endpoints (c : Setup) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ X P ω N a b (r : ℕ), steps X → Active c P ω X N a →
      Active c P ω X N b → index c a ≤ r → N ≤ index c b+r →
      |payment c X N ω-(debit c X ω b-debit c X ω a)| ≤ D*(r+1) ∧
      |displacement c X N-((c.column b.point:ℝ)-c.column a.point)| ≤ D*(r+1) ∧
      |(N:ℝ)-((index c b:ℝ)-index c a)| ≤ D*(r+1) := by
  obtain ⟨M,hm,hM⟩ := debit_boundary c
  refine ⟨2*M+2+2*c.f.layers,by positivity,?_⟩
  intro X P ω N a b r hx ha hb hr hs
  have h₁ := abs_le.mp (hM X P ω N a hx ha).1
  have h₂ := abs_le.mp (hM X P ω N b hx hb).2
  have hr' : (index c a:ℝ) ≤ r := by exact_mod_cast hr
  have hs' : (N:ℝ) ≤ index c b+r := by exact_mod_cast hs
  have hd : 2*M ≤ 2*M+2+2*(c.f.layers:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) c.f.layers]
  refine ⟨?_,(endpoint_space hx ha hb hr hs).trans ?_,(endpoint_time ha hb hr hs).trans ?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right hd (by positivity))
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hr' hm,
      mul_le_mul_of_nonneg_left hs' hm]
  · gcongr
    linarith
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) c.f.layers]

theorem payment_from_cuts (c : Setup) (P r : ℕ) (L : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ X ω a b, steps X → Active c P ω X N a →
      Active c P ω X N b → index c a ≤ r → N ≤ index c b+r →
      debit c X ω b-debit c X ω a ≤ L*N → payment c X N ω ≤ (L+1)*N := by
  obtain ⟨D,_,hD⟩ := endpoints c
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (D*(r+1)))] with N hN
  intro X ω a b hx ha hb hr hs h
  linarith only [h,hN,(abs_le.mp (hD X P ω N a b r hx ha hb hr hs).1).2]

end
end KPZ.Panels
