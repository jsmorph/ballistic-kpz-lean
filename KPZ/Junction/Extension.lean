module

public import KPZ.Junction.Collect

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local

def margin (K P : ℕ) := 4*(K+P+1)

variable {J P T K R : ℕ} {z x y d : Point} {w : List Point}

theorem mem_ball : x ∈ Lattice.ball z R ↔ Lattice.distance z x ≤ R := by
  rw [Lattice.ball,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc,distance_bounds,
    abs_le,abs_le]
  omega

theorem inside_diamond (hx : Cone (past T z) x) (hy : Cone x (future T z)) :
    Lattice.distance z x ≤ T := by
  simp only [Cone,past,future,distance_bounds,abs_le] at hx hy ⊢
  omega

theorem to_past (hs : Spacing J P) (ht : margin K P ≤ T)
    (h : Lattice.distance z x ≤ K+1) :
    Slow J (past T z) (past J x) ∧ Cone (past J x) (future T z) := by
  have := hs.wide
  rw [margin] at ht
  rw [distance_bounds,abs_le,abs_le] at h
  simp only [Slow,Cone,past,future,abs_eq_max_neg]
  omega

theorem to_future (hs : Spacing J P) (ht : margin K P ≤ T)
    (h : Lattice.distance z x ≤ K+1) :
    Slow J (future J x) (future T z) ∧ Cone (past T z) (future J x) := by
  have := hs.wide
  rw [margin] at ht
  rw [distance_bounds,abs_le,abs_le] at h
  simp only [Slow,Cone,past,future,abs_eq_max_neg]
  omega

namespace Setup

variable (c : Setup) {ω : Inputs} {a b : Marked} {p : List Vertex} {q : ℝ}

def neighborhood (P T : ℕ) (z : Point) (ω : Inputs) :=
  ∑ x ∈ Lattice.ball z T, c.light P x ω

def localBudget (P T : ℕ) (z : Point) (ω : Inputs) :=
  2*joinBound P * c.neighborhood P T z ω

theorem neighborhood_nonneg (P T : ℕ) (z : Point) (ω : Inputs) :
    0 ≤ c.neighborhood P T z ω :=
  Finset.sum_nonneg (fun _ _ => c.light_nonneg _ _ _)

theorem neighborhood_le (h : Lattice.distance z x ≤ T) :
    c.light P x ω ≤ c.neighborhood P T z ω :=
  Finset.single_le_sum (f := fun y => c.light P y ω)
    (fun _ _ => c.light_nonneg _ _ _) (mem_ball.mpr h)

theorem chargeList_localBudget (h : Plan J x y w) (h₁ : Cone (past T z) x)
    (h₂ : Cone y (future T z)) :
    c.chargeList P w ω ≤ c.localBudget P T z ω := by
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (joinBound_pos _).le)
  have hn : w.Nodup := h.ordered.imp fun hk he => hk.2.ne (congrArg Prod.fst he)
  rw [← List.sum_toFinset _ hn,neighborhood]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => c.light_nonneg _ _ _)
  intro d hd
  obtain ⟨hx,hy⟩ := h.between (List.mem_toFinset.mp hd)
  exact mem_ball.mpr (inside_diamond (h₁.trans hx) (hy.trans h₂))

theorem around_inside (h : Lattice.distance z x ≤ T) (hd : R+2 ≤ T) :
    c.around x R ⊆ c.square z (2*T) :=
  (around_add h).trans ((c.around_square _ _).trans (square_mono (by omega)))

theorem in_square (hs : Spacing J P) (ht : 3*P+2 ≤ T)
    (h₁ : Cone (past T z) x) (h₂ : Cone y (future T z)) (h : Slow J x y) (ω : Inputs) :
    c.Linked ω (c.junction P x ω) (c.junction P y ω)
      (c.localBudget P T z ω) (c.square z (2*T)) := by
  obtain ⟨w,hw⟩ := h.plan hs
  apply Linked.mono _ (c.chargeList_localBudget hw h₁ h₂) (Set.Subset.refl _)
  apply c.connect_plan hs hw
  intro d hd
  obtain ⟨hx,hy⟩ := hw.between hd
  exact c.around_inside (inside_diamond (h₁.trans hx) (hy.trans h₂)) ht

theorem vertical (hs : Spacing J P) (ht : 3*P+2 ≤ T) (z : Point) (ω : Inputs) :
    c.Linked ω (c.junction P (past T z) ω) (c.junction P (future T z) ω)
      (c.localBudget P T z ω) (c.square z (2*T)) := by
  apply c.in_square hs ht (Cone.refl _) (Cone.refl _)
  simp only [Slow,past,future,sub_self,abs_zero]
  have := hs.wide
  omega

variable {c}

theorem square_tile {u : Vertex} (h : u ∈ c.square z K) :
    Lattice.distance z (c.tile u) ≤ K+1 :=
  c.base_near.mp (box_add (square_cell h) (box_symm (c.cell_tile _)))

theorem join_localBudget (hs : Spacing J P) (ht : margin K P ≤ T)
    (hd : Lattice.distance z d ≤ K+1+J) (hy : Lattice.distance d y ≤ 3*P) :
    joinBound P * (c.light P d ω + c.light P y ω) ≤ c.localBudget P T z ω ∧
      c.around d (5*P) ⊆ c.square z (2*T) := by
  have := hs.wide
  have := hs.large
  rw [margin] at ht
  have hx := (distance_add hd hy).trans (show K+1+J+3*P ≤ T by omega)
  refine ⟨?_,(around_add hd).trans ((c.around_square _ _).trans (square_mono (by omega)))⟩
  unfold localBudget
  rw [mul_comm 2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (joinBound_pos P).le
  rw [two_mul]
  exact add_le_add (c.neighborhood_le (hd.trans (by omega))) (c.neighborhood_le hx)

theorem incoming (hs : Spacing J P) (ht : margin K P ≤ T)
    (ha : c.Available P y ω a) (hx : a.point ∈ c.square z K) :
    c.Linked ω (c.junction P (past T z) ω) a
      (2*c.localBudget P T z ω) (c.square z (2*T)) := by
  let d := past J (c.tile a.point)
  have ht' : 3*P+2 ≤ T := by unfold margin at ht; omega
  obtain ⟨h₁,h₂⟩ := to_past hs ht (square_tile hx)
  have hL := c.in_square hs ht' (Cone.refl _) h₂ h₁ ω
  have hh : c.row a.point - d.1 = J := by simp [d,past,tile]
  have h₃ : 3*|c.column a.point-d.2| ≤ (J:ℤ) := by simp [d,past,tile]
  have hd := distance_add (square_tile hx) (past_near J _)
  obtain ⟨h₄,h₅⟩ := join_localBudget (c := c) (ω := ω) hs ht hd
    (nearby_base (z := d) ha hs (by rw [abs_le]; omega) h₃)
  have hR := (enter hs ha hh.ge (by omega) h₃).mono h₄ h₅
  rw [two_mul]
  exact hL.append hR

theorem outgoing (hs : Spacing J P) (ht : margin K P ≤ T)
    (ha : c.Available P y ω a) (hx : a.point ∈ c.square z K) :
    c.Linked ω a (c.junction P (future T z) ω)
      (2*c.localBudget P T z ω) (c.square z (2*T)) := by
  let d := future J (c.tile a.point)
  have ht' : 3*P+2 ≤ T := by unfold margin at ht; omega
  obtain ⟨h₁,h₂⟩ := to_future hs ht (square_tile hx)
  have hR := c.in_square hs ht' h₂ (Cone.refl _) h₁ ω
  have hh : d.1 - c.row a.point = J := by simp [d,future,tile]
  have h₃ : 3*|c.column a.point-d.2| ≤ (J:ℤ) := by simp [d,future,tile]
  have hd := distance_add (square_tile hx) (future_near J _)
  obtain ⟨h₄,h₅⟩ := join_localBudget (c := c) (ω := ω) hs ht hd
    (nearby_base (z := d) ha hs (by rw [abs_le]; omega) h₃)
  rw [add_comm (c.light _ _ _)] at h₄
  have hL := (leave hs ha hh.ge (by omega) h₃).mono h₄ h₅
  rw [two_mul]
  exact hL.append hR

theorem Follows.last (h : c.Follows ω a b q p) : b.point ∈ a.point::p := by
  obtain ⟨_,hw,_⟩ := h
  exact hw.last

theorem local_payment (hs : Spacing J P) (ht : margin K P ≤ T)
    (ha : c.Available P x ω a) (hb : c.Available P y ω b) (h : c.Follows ω a b q p)
    (hp : ∀ u ∈ a.point::p, u ∈ c.square z K) :
    -c.saving P T z ω - 4*c.localBudget P T z ω ≤ q := by
  obtain ⟨v,l,h₁,hv,hl⟩ := incoming hs ht ha (hp _ List.mem_cons_self)
  obtain ⟨r,t,h₂,hr,ht'⟩ := outgoing hs ht hb (hp _ h.last)
  have hu : K ≤ 2*T := by unfold margin at ht; omega
  have hx := ((h₁.append h).append h₂).saving (S := c.square z (2*T)) (by
    intro u hw
    simp only [List.mem_cons,List.mem_append] at hw
    rcases hw with rfl|(hw|hw)|hw
    · exact hl _ List.mem_cons_self
    · exact hl _ (List.mem_cons_of_mem _ hw)
    · exact square_mono hu (hp _ (List.mem_cons_of_mem _ hw))
    · exact ht' _ (List.mem_cons_of_mem _ hw))
  unfold saving
  linarith only [hx,(le_abs_self v).trans hv,(le_abs_self r).trans hr]

end Setup

end
end KPZ.Junction
