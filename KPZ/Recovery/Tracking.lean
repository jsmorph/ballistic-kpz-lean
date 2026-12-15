module

public import KPZ.Recovery.Mean

@[expose] public section

namespace KPZ.Recovery

open MeasureTheory Set Filter Topology Penalty Road Local Junction Hull
open scoped Classical
noncomputable section

variable {U : Ultrafilter ℕ} {C : ℕ → Setup} {J P T : ℕ}
  {κ K D h L ε η u : ℝ} {c : Setup} {ω : Inputs}

open Tests Realize

variable {j : ℤ} {ν ξ δ : ℝ} {w : List Point}

variable {f : Frame} {z : ℝ} {a p : Point} {R : ℕ}

theorem box_error (hp : p ∈ box c.f (c.base a) R) (hz : |z| ≤ 1)
    (hs : f.slope*c.f.layers = z*c.f.drift) :
    |(p.2:ℝ)-f.slope*p.1| ≤ (|(a.2:ℝ)-z*a.1|+2*R)*c.f.drift := by
  have hx : |(p.2:ℝ)-a.2*c.f.drift| ≤ R*(c.f.drift:ℝ) := by
    exact_mod_cast (show |p.2-a.2*c.f.drift| ≤ R*c.f.drift from hp.2)
  have ht : |(p.1:ℝ)-a.1*c.f.layers| ≤ R*(c.f.layers:ℝ) := by
    exact_mod_cast (show |p.1-a.1*c.f.layers| ≤ (R:ℤ)*c.f.layers from hp.1)
  have hd := c.scale.drift_real
  have hy : |f.slope*((p.1:ℝ)-a.1*c.f.layers)| ≤ R*(c.f.drift:ℝ) := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans
    have hu := congrArg abs hs
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) c.f.layers),abs_of_pos hd] at hu
    rw [mul_left_comm,hu]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hd.le hz) (Nat.cast_nonneg _)
  have hh := mul_le_mul_of_nonneg_right
    (le_abs_self ((a.2:ℝ)-z*a.1)) hd.le
  have hl := mul_le_mul_of_nonneg_right
    (neg_le_abs ((a.2:ℝ)-z*a.1)) hd.le
  have he := congrArg (fun x => (a.1:ℝ)*x) hs
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith only [he,hx,hy,hh,hl]

theorem row_abs (hr : nodeRadius P ≤ T) {v : Vertex} (hv : cell v ∈ slab c P T) :
    |(c.row v:ℝ)| ≤ 2*T := by
  have hd := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hr) (Int.natCast_nonneg c.f.layers)
  have h₁ := c.layer_range v
  simp only [slab,mem_ofPred_eq] at hv
  have hp : 0 < (c.f.layers:ℤ) := by exact_mod_cast c.layers
  have hu : c.row v ≤ 2*(T:ℤ) := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc]
    omega
  have hl : -(T:ℤ) < c.row v + 1 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [neg_mul]
    omega
  exact_mod_cast (show |c.row v| ≤ 2*(T:ℤ) by rw [abs_le]; omega)

theorem source_bound (hr : nodeRadius P ≤ T) (hz : |z| ≤ 1) (hz' : z*T = j)
    (hu : |u-z| ≤ ξ) (hs : f.slope*c.f.layers = z*c.f.drift)
    (h₁ : 2*(nodeRadius P:ℝ)*c.f.drift ≤ f.radius)
    (h₂ : (2+3*ξ*T)*c.f.drift ≤ f.radius)
    (hp : p ∈ domain c P T j (strip c u 0 (ξ*T))) :
    |(p.2:ℝ)-f.slope*p.1| ≤ f.radius := by
  rcases hp with ⟨ht,(he|he)|⟨v,hv,rfl⟩⟩
  · apply (box_error he hz hs).trans
    simpa using h₁
  · apply (box_error he hz hs).trans
    simpa [finish,hz'] using h₁
  apply (box_error (c.cell_tile v) hz hs).trans
  have hd := c.scale.drift_real
  have hr' := mul_le_mul hu (row_abs hr ht) (abs_nonneg _) ((abs_nonneg _).trans hu)
  rw [← abs_mul,sub_mul] at hr'
  simp only [strip,mem_ofPred_eq,add_zero] at hv
  apply le_trans _ h₂
  apply mul_le_mul_of_nonneg_right _ hd.le
  simp only [Setup.tile,Nat.cast_one]
  linarith only [abs_sub_le (c.column v:ℝ) (u*c.row v) (z*c.row v),hv,hr']

end
end KPZ.Recovery
