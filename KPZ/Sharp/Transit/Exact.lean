module

public import KPZ.Sharp.Transit.Charges

@[expose] public section

namespace KPZ.Sharp.Transit

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Packing Output

variable {g : Grid} {c : Setup} {s : Bool} {u : Fin g.rows} {i j k : ℤ}
  {v w : Vertex} {ω η : Inputs} {a : Point} {l : Label c.f}
  {Λ : ℕ} {z : Environment} {X : ℤ → ℤ} {q r : ℝ} {p t : List Vertex}

theorem charge_step (h : Arc Λ z v w q) (hv : Through X v) (hw : Through X w) :
    costBetween Λ z X (after v) (after w) =
      charge Λ v w q + overhead Λ w-overhead Λ v := by
  cases h with
  | stay j x =>
    simp only [Through] at hv hw
    rw [after,after,costBetween_step,hv,hw,stepCost_stay]
    simp only [charge,duration_site,overhead,cost,Int.cast_add,Int.cast_one]
    ring
  | enter j x k hk =>
    simp only [Through] at hv hw
    have hne : X (j+1) ≠ x := by omega
    rw [after,after,costBetween_step,hv,stepCost_jump _ _ _ hne]
    simp only [charge,duration,Vertex.height,overhead,cost,Int.cast_add,Int.cast_mul,
      Int.cast_ofNat,Int.cast_one]
    ring
  | leave =>
    simp only [costBetween,after,sub_self,Int.toNat_zero,travel_zero,charge,duration,
      Vertex.height,overhead,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one]
    ring

theorem charge_trace (h : Walk Λ z v w q p) (hv : ∀ a ∈ v::p, Through X a) :
    costBetween Λ z X (after v) (after w) =
      charge Λ v w q + overhead Λ w-overhead Λ v := by
  induction h with
  | nil => simp [costBetween,charge,duration]
  | @cons a d b x y p e h ih =>
    obtain ⟨ha,hp⟩ := List.forall_mem_cons.mp hv
    rw [costBetween_add _ _ _ (after_mono e.increasing.le) (after_mono h.time),
      charge_step e ha (hp _ List.mem_cons_self),ih hp,charge_append _ _ d]
    ring

theorem compare_prices {a b d e : Marked} (ha : a.point = d.point) (hb : b.point = e.point)
    (h : c.Follows ω a b q p) (k : c.Follows ω d e r t)
    (hh : ∀ v ∈ a.point::p, Through X v) (hk : ∀ v ∈ d.point::t, Through X v) :
    (a.value-d.value)-(b.value-e.value) = q-r := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := k
  have h₁ := charge_trace hx hh
  have h₂ := charge_trace hy hk
  rw [ha,hb] at h₁
  have he : charge c.Λ d.point e.point x = charge c.Λ d.point e.point y := by
    linarith only [h₁,h₂]
  rw [Setup.cost,Setup.cost,Setup.corrected,Setup.corrected,ha,hb,he]
  ring

theorem run_relabeled {a' d' : Marked}
    (hv : Through ((l.route a).site ω) a'.point) (hw : Through ((l.route a).site ω) d'.point)
    (ht : time c a'.point ≤ time c d'.point) (ha : InWindow c.f a 200 a'.point)
    (hb : InWindow c.f a 200 d'.point) {F G : ℝ}
    (hf : |(stamp c l a a'.point ω).value-a'.value| ≤ F)
    (hg : |(stamp c l a d'.point ω).value-d'.value| ≤ G) :
    ∃ q p, c.Follows ω a' d' q p ∧
      |q| ≤ (time c d'.point-time c a'.point) * rate c l a ω + F + G ∧
      ∀ z ∈ a'.point::p, Through ((l.route a).site ω) z := by
  obtain ⟨q,p,hp,hq,hs⟩ := run hv hw ht ha hb
  refine ⟨_,p,hp.relabel rfl rfl,?_,hs⟩
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hf,abs_le.mp hg,abs_le.mp hq]

end
end KPZ.Sharp.Transit
