module

public import KPZ.Junction.Offers

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local

theorem cell_shift (u : Vertex) (a : Point) : cell (u.shift a) = cell u + a := by
  cases u <;> rfl

theorem mark_shift_back (a : Marked) (x : Point) : (a.shift x).shift (-x) = a := by
  rw [Marked.shift,Marked.shift,Vertex.shift_add,add_neg_cancel,Vertex.shift_zero]

theorem mark_reflect_back (a : Marked) : a.reflect.reflect = a := by
  rw [Marked.reflect,Marked.reflect,unflip]

namespace Setup

variable {c : Setup} {a b : Marked} {ω η : Inputs} {S T : Set Vertex}
  {z y : Point} {R D : ℕ} {u : Vertex}

theorem savingAt_measurable (c : Setup) (S : Set Vertex) {A B : Inputs → Marked}
    (ha : Measurable (fun ω => (A ω).point)) (hb : Measurable (fun ω => (B ω).point))
    (ha' : Measurable (fun ω => (A ω).value)) (hb' : Measurable (fun ω => (B ω).value)) :
    Measurable (fun ω => c.savingAt S (A ω) (B ω) ω) := by
  simp_rw [savingAt_eq]
  refine Measurable.iSup fun p => ?_
  have hm : Measurable (fun ω => Permitted S (A ω).point (B ω).point p) :=
    (measurable_of_countable (fun x : Vertex × Vertex => Permitted S x.1 x.2 p)).comp
      (ha.prodMk hb)
  have hw : Measurable (fun ω => walkPay c.Λ ω.1 (A ω).point p) :=
    measurable_choice (I := fun ω => (A ω).point) (F := fun u ω => walkPay c.Λ ω.1 u p) ha
      (fun u => (measurable_walkPay _ u p).comp measurable_fst)
  have hd : Measurable (fun ω => duration c.Λ (A ω).point (B ω).point) :=
    (measurable_of_countable (fun x : Vertex × Vertex => duration c.Λ x.1 x.2)).comp
      (ha.prodMk hb)
  have hc : Measurable (fun ω => c.cost (A ω) (B ω) (walkPay c.Λ ω.1 (A ω).point p)) :=
    (((((measurable_const.mul hd).sub hw).div_const _).sub hb').add ha')
  exact Measurable.ite (measurableSet_setOfPred.mpr hm)
    (measurable_const.max hc.neg) measurable_const

theorem savingAt_congr (he : ∀ u ∈ S, Agree ω η (cell u)) :
    c.savingAt S a b ω = c.savingAt S a b η := by
  apply le_antisymm
  · refine savingAt_le (c.savingAt_nonneg _ _ _ _) fun q p hq hp => ?_
    exact (hq.transfer fun _ hu => he _ (hp _ hu)).saving hp
  · refine savingAt_le (c.savingAt_nonneg _ _ _ _) fun q p hq hp => ?_
    exact (hq.transfer fun _ hu => ⟨(he _ (hp _ hu)).1.symm,(he _ (hp _ hu)).2.symm⟩).saving hp

theorem savingAt_shift (c : Setup) (a b : Marked) (ω : Inputs) (x : Point)
    (h : ∀ u : Vertex, u.shift x ∈ T ↔ u ∈ S) :
    c.savingAt T (a.shift x) (b.shift x) ω = c.savingAt S a b (shift x ω) := by
  apply le_antisymm
  · refine savingAt_le (c.savingAt_nonneg _ _ _ _) fun q p hq hp => ?_
    have hr := hq.unshift x
    rw [mark_shift_back,mark_shift_back] at hr
    apply hr.saving
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact (h _).mp (hp _ List.mem_cons_self)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    rw [← h,unshift]
    exact hp _ (List.mem_cons_of_mem _ hv)
  · refine savingAt_le (c.savingAt_nonneg _ _ _ _) fun q p hq hp => ?_
    apply hq.shift.saving
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact (h _).mpr (hp _ List.mem_cons_self)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact (h _).mpr (hp _ (List.mem_cons_of_mem _ hv))

theorem savingAt_reflect_le (c : Setup) (a b : Marked) (ω : Inputs)
    (h : ∀ u : Vertex, u ∈ S → u.flip ∈ T) :
    c.savingAt S a b ω ≤ c.savingAt T a.reflect b.reflect (flip ω) := by
  refine savingAt_le (c.savingAt_nonneg _ _ _ _) fun q p hq hp => ?_
  apply hq.reflect.saving
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact h _ (hp _ List.mem_cons_self)
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  exact h _ (hp _ (List.mem_cons_of_mem _ hv))

theorem savingAt_reflect (c : Setup) (a b : Marked) (ω : Inputs)
    (h : ∀ u : Vertex, u.flip ∈ T ↔ u ∈ S) :
    c.savingAt T a.reflect b.reflect (flip ω) = c.savingAt S a b ω := by
  refine le_antisymm ?_ (c.savingAt_reflect_le _ _ _ fun u => (h u).mpr)
  have ht := c.savingAt_reflect_le (S := T) (T := S) a.reflect b.reflect (flip ω)
    (fun u hu => (h u.flip).mp (by rwa [unflip]))
  rwa [mark_reflect_back,mark_reflect_back,Road.flip_flip] at ht

def square (c : Setup) (z : Point) (R : ℕ) : Set Vertex :=
  {u | |u.height-2*(c.base z).1| ≤ 2*R*c.f.layers ∧
    |u.position-2*(c.base z).2| ≤ 2*R*c.f.drift}

theorem square_shift (c : Setup) (z b : Point) (R : ℕ) (u : Vertex) :
    u.shift (c.base b) ∈ c.square (z+b) R ↔ u ∈ c.square z R := by
  simp only [square,Set.mem_ofPred_eq,Vertex.shift_height,Vertex.shift_position,c.base_add,
    Prod.fst_add,Prod.snd_add,mul_add,add_sub_add_right_eq_sub]

theorem square_reflect (c : Setup) (z : Point) (R : ℕ) (u : Vertex) :
    u.flip ∈ c.square (mirror z) R ↔ u ∈ c.square z R := by
  simp only [square,Set.mem_ofPred_eq,Vertex.flip_height,Vertex.flip_position,c.base_mirror]
  simp only [mirror,mul_neg,neg_sub_neg,abs_sub_comm (2*(c.base z).2)]

theorem square_cell (h : u ∈ c.square z R) : cell u ∈ box c.f (c.base z) R := by
  cases u <;> simp only [square,Set.mem_ofPred_eq,cell,box,Vertex.height,Vertex.position,
    mul_assoc,abs_le] at h ⊢ <;> omega

theorem around_square (c : Setup) (z : Point) (R : ℕ) : c.around z R ⊆ c.square z (R+2) := by
  intro u hu
  have ht := box_add (c.base_near.mpr (show Lattice.distance z (c.tile u) ≤ R from hu))
    (c.cell_tile u)
  have hd := c.drift
  have hl := c.layers
  cases u <;> simp only [square,Set.mem_ofPred_eq,cell,box,Vertex.height,Vertex.position,
    mul_assoc,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_mul,one_mul,abs_le] at ht ⊢ <;> omega

theorem square_mono (h : R ≤ D) : c.square z R ⊆ c.square z D := by
  intro u hu
  have hp : 2*(R:ℤ) ≤ 2*D := by omega
  exact ⟨hu.1.trans (mul_le_mul_of_nonneg_right hp (by positivity)),
    hu.2.trans (mul_le_mul_of_nonneg_right hp c.drift.le)⟩

end Setup

end
end KPZ.Junction
