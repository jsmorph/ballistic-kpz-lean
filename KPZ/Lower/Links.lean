module

public import KPZ.Lower.Light

@[expose] public section

namespace KPZ.Lower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Junction Tests Hull Realize

variable {P J G T : ℕ} {x y z d : Point} {a : Marked}
  {c : Setup} {ω : Inputs} {w : List Point}

theorem single_le (h : Lattice.distance z x ≤ T) :
    c.light P x ω ≤ totalLight c P z T ω := by
  have hv : Lattice.Valid z T 1 [x] :=
    ⟨by simpa [Lattice.cost] using h,List.nodup_iff_count_le_one.mp (by simp)⟩
  simpa [totalLight] using hv.le_bestList (f := fun y => c.light P y ω)
    (fun _ => c.light_nonneg _ _ _)

theorem mid_link (hs : Spacing J P) (ht : 3*P+2 ≤ T)
    (h₁ : Cone (past T z) x) (h₂ : Cone y (future T z)) (h : Slow J x y) :
    c.Linked ω (c.junction P x ω) (c.junction P y ω)
      (funds c P z (3*T) ω) (c.square z (2*T)) := by
  obtain ⟨w,hw⟩ := h.plan hs
  have hd := inside_diamond h₁ (hw.cone.trans h₂)
  have hh : (y.1-x.1).toNat ≤ 2*T := by
    have ht₁ := h₁.time
    have ht₂ := h₂.time
    simp only [past,future] at ht₁ ht₂
    omega
  apply Setup.Linked.mono _ (charge_le hw (by omega)) (Set.Subset.refl _)
  apply c.connect_plan hs hw
  intro u hu
  obtain ⟨hx,hy⟩ := hw.between hu
  exact c.around_inside (inside_diamond (h₁.trans hx) (hy.trans h₂)) ht

theorem cut_link (hs : Spacing J P) (ht : margin G P ≤ T)
    (hd : Lattice.distance z d ≤ G+1+J) (hy : Lattice.distance d y ≤ 3*P) :
    joinBound P * (c.light P d ω + c.light P y ω) ≤ funds c P z (3*T) ω ∧
      c.around d (5*P) ⊆ c.square z (2*T) := by
  have := hs.wide
  have := hs.large
  unfold margin at ht
  have hx := distance_add hd hy
  refine ⟨?_,(Setup.around_add hd).trans
    ((c.around_square _ _).trans (Setup.square_mono (by omega)))⟩
  rw [funds,mul_comm 2 (joinBound P),mul_assoc (joinBound P) 2]
  apply mul_le_mul_of_nonneg_left _ (joinBound_pos _).le
  rw [two_mul]
  exact add_le_add (single_le (hd.trans (by omega))) (single_le (hx.trans (by omega)))

theorem incoming (hs : Spacing J P) (ht : margin G P ≤ T)
    (ha : c.Available P y ω a) (hx : Lattice.distance z (c.tile a.point) ≤ G+1) :
    c.Linked ω (c.junction P (past T z) ω) a
      (2*funds c P z (3*T) ω) (c.square z (2*T)) := by
  let d := past J (c.tile a.point)
  have ht' : 3*P+2 ≤ T := by unfold margin at ht; omega
  obtain ⟨h₁,h₂⟩ := to_past hs ht hx
  have hL := mid_link (c := c) (ω := ω) hs ht' (Cone.refl _) h₂ h₁
  have hh : c.row a.point - d.1 = J := by simp [d,past,Setup.tile]
  have h₃ : 3*|c.column a.point-d.2| ≤ (J:ℤ) := by simp [d,past,Setup.tile]
  have hd := distance_add hx (past_near J _)
  obtain ⟨h₄,h₅⟩ := cut_link (c := c) (ω := ω) hs ht hd
    (Setup.nearby_base (z := d) ha hs (by rw [abs_le]; omega) h₃)
  have hR := (Setup.enter hs ha hh.ge (by omega) h₃).mono h₄ h₅
  rw [two_mul]
  exact hL.append hR

theorem outgoing (hs : Spacing J P) (ht : margin G P ≤ T)
    (ha : c.Available P y ω a) (hx : Lattice.distance z (c.tile a.point) ≤ G+1) :
    c.Linked ω a (c.junction P (future T z) ω)
      (2*funds c P z (3*T) ω) (c.square z (2*T)) := by
  let d := future J (c.tile a.point)
  have ht' : 3*P+2 ≤ T := by unfold margin at ht; omega
  obtain ⟨h₁,h₂⟩ := to_future hs ht hx
  have hR := mid_link (c := c) (ω := ω) hs ht' h₂ (Cone.refl _) h₁
  have hh : d.1 - c.row a.point = J := by simp [d,future,Setup.tile]
  have h₃ : 3*|c.column a.point-d.2| ≤ (J:ℤ) := by simp [d,future,Setup.tile]
  have hd := distance_add hx (future_near J _)
  obtain ⟨h₄,h₅⟩ := cut_link (c := c) (ω := ω) hs ht hd
    (Setup.nearby_base (z := d) ha hs (by rw [abs_le]; omega) h₃)
  rw [add_comm (c.light _ _ _)] at h₄
  have hL := (Setup.leave hs ha hh.ge (by omega) h₃).mono h₄ h₅
  rw [two_mul]
  exact hL.append hR

end
end KPZ.Lower
