module

public import KPZ.Later.Exterior

@[expose] public section

namespace KPZ.Later

open MeasureTheory Set Filter Penalty Road Local Junction
open scoped Classical
noncomputable section

variable {d c : Setup} {i j k t : ℤ} {ω : Inputs} {n m : ℕ}
open Access
variable {H : ℤ} {g T : ℕ}
variable {r : Route} {E : Ends} {D : Inputs → ℝ} {S : Set Point}

def Joins (r : Route) (E : Ends) (j : ℤ) (n : ℕ) :=
  ∀ ω, E.left ω = .site j (r.site ω j) ∧ E.right ω = .site (j+n) (r.site ω (j+n))

theorem path_joins (d : Setup) (j : ℤ) (g : ℕ) :
    Joins (path d) (ends d j (j+g)) (cut d j) (length d g) := by
  intro ω
  simp only [ends,endpoint,end_time,cut_site,and_self]

theorem arc_joins (d : Setup) (hj : falls j = true) (hk : falls (j+g) = false)
    (hg : 0 < g) :
    Joins (arc d j (j+g)) (ends d j (j+g)) (cut d j) (length d g) := by
  have hk' : falls (j+g) = !(falls j) := by rw [hk,hj]; rfl
  have h : j < j+g := by omega
  intro ω
  simp only [ends,endpoint,end_time,arc_left d h hk',arc_right d h hk',and_self]

theorem Joins.price (h : Joins r E j n) (c : Setup) (ω : Inputs) :
    r.charge c.Λ j n ω / c.β = c.balance (E.last ω) ω - c.balance (E.first ω) ω +
      r.defect c.Λ j n ω / c.β := by
  simp only [Ends.first,Ends.last,Setup.balance,(h ω).1,(h ω).2,
    correction,Route.defect,Route.mark]
  ring

theorem Joins.spans (h : Joins r E j n) {i : ℕ} (hj : 0 ≤ j)
    (ha : j ≤ Panels.layer c (i*T)) (hb : Panels.layer c ((i+1)*T) ≤ j+n)
    (hd : r.defect c.Λ j n ω / c.β ≤ D ω) :
    E.Spans c (r.site ω) T i ω (D ω) := by
  have hh : r.charge c.Λ j n ω / c.β ≤
      c.balance (E.last ω) ω - c.balance (E.first ω) ω + D ω :=
    (h.price c ω).trans_le (add_le_add_right hd _)
  refine ⟨by rw [(h ω).1]; rfl,by rw [(h ω).2]; rfl,
    by rw [(h ω).1]; simp only [Vertex.height]; omega,
    by rw [(h ω).1]; simp only [Vertex.height]; omega,
    by rw [(h ω).2]; simp only [Vertex.height]; omega,?_⟩
  apply le_trans _ hh
  simp only [Panels.debit,Ends.first,Ends.last,(h ω).1,(h ω).2,toVertex,after,overhead,
    Route.charge,sub_zero]
  have he := travel_between c.Λ ω.1 (r.site ω) hj (show j ≤ j+n by omega)
  rw [sub_zero,sub_zero,add_sub_cancel_left,Int.toNat_natCast] at he
  rw [he]
  exact le_of_eq (by ring)

theorem Joins.detour (h : Joins r E j n)
    (hs : ∀ v, Through (r.site ω) v → cell v ∉ S) (hd : r.defect c.Λ j n ω / c.β ≤ D ω) :
    E.Detour c S D ω := by
  obtain ⟨q,w,hq,he,hw⟩ := Along.full c.Λ ω.1 _ (r.steps ω) j n
  refine ⟨r.charge c.Λ j n ω / c.β,w,⟨q,?_,?_⟩,?_,(h.price c ω).trans_le (add_le_add_right hd _)⟩
  · simpa only [Ends.first,Ends.last,(h ω).1,(h ω).2] using hq
  · simp only [Setup.cost,Setup.corrected,Ends.first,Ends.last,(h ω).1,(h ω).2,he,sub_zero,
      add_zero,Route.charge]
  · intro v hv
    apply hs v
    simp only [Ends.first,(h ω).1] at hv
    exact hw v hv

def allowance (c d : Setup) (j : ℤ) (g : ℕ) (ω : Inputs) :=
  ((path d).defect c.Λ (cut d j) (length d g) ω +
    (arc d j (j+g)).defect c.Λ (cut d j) (length d g) ω) / c.β

theorem allowance_int (c d : Setup) (j : ℤ) (g : ℕ) :
    Integrable (allowance c d j g) (inputs c.Λ) :=
  ((((path d).defect_regular _ _ _).2.add ((arc d j (j+g)).defect_regular _ _ _).2).div_const _)

theorem allowance_mean (hΛ : d.Λ = c.Λ) (j : ℤ) (g : ℕ) :
    2*(∫ ω, allowance c d j g ω ∂inputs c.Λ) ≤ 32*g*(d.β/c.β) := by
  unfold allowance
  rw [← hΛ,integral_div,integral_add ((path d).defect_regular _ _ _).2
    ((arc d j (j+g)).defect_regular _ _ _).2]
  have h := arc_budget d j (j+g) (cut d j) (4*g)
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add (path_budget d j g) h) c.positive.le)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

theorem routes (c : Setup) (hj : falls j = true) (hk : falls (j+g) = false)
    (hg : 0 < g) (hj' : 0 ≤ cut d j) (H : ℤ) :
    ∀ᵐ ω ∂inputs c.Λ, 0 ≤ allowance c d j g ω ∧
      (ends d j (j+g)).Detour c (interior d j (j+g) H) (allowance c d j g) ω ∧
      ∀ i T : ℕ, cut d j ≤ Panels.layer c (i*T) → Panels.layer c ((i+1)*T) ≤ cut d (j+g) →
        (ends d j (j+g)).Spans c ((path d).site ω) T i ω (allowance c d j g ω) := by
  filter_upwards [(path d).defect_nonneg c.valid (cut d j) (length d g),
    (arc d j (j+g)).defect_nonneg c.valid (cut d j) (length d g)] with ω ha hb
  refine ⟨div_nonneg (add_nonneg ha hb) c.positive.le,
    (arc_joins d hj hk hg).detour (fun _ => outside d hj hk)
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left ha) c.positive.le),?_⟩
  intro i T hl hr
  rw [← end_time] at hr
  exact (path_joins d j g).spans hj' hl hr
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right hb) c.positive.le)

end
end KPZ.Later
