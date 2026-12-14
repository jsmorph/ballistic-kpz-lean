module

public import KPZ.Local.Cuts

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road

variable {f : Frame} {Λ n m R : ℕ} {a b : Point} {r : Rule f} {l t : Label f}
  {F : Inputs → ℝ} {β : ℝ}

theorem travel_abs (Λ : ℕ) (z : Environment) (X : ℤ → ℤ) (j : ℤ) (n : ℕ) :
    |travel Λ z X j n| ≤ n*(|v Λ*(tau Λ:ℝ)|+Λ+1) := by
  unfold travel
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (s := Finset.range n)
    (fun i _ => cost_abs Λ (j+i,X (j+i)) (direction (X (j+i)) (X (j+i+1))) z)).trans
  simp [mul_add]

theorem correction_bounded (h : Scale f n m) (Λ : ℕ) (r : Rule f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Label f) (a : Point) (ω : Inputs),
      |bill Λ r l a ω| ≤ C ∧ ∀ u, l.Visits a ω u → |GAt Λ r l a u ω| ≤ C := by
  obtain ⟨M,hM,hm⟩ := G_bounded h Λ r
  let D := |v Λ*(tau Λ:ℝ)|+Λ+1
  have hd : 0 ≤ D := by unfold D; positivity
  have hp : 0 ≤ f.layers*D := by positivity
  refine ⟨2*f.layers*D + 3*M + D,by positivity,fun l a ω => ?_⟩
  have hc : |bill Λ r l a ω| ≤ f.layers*D + 2*M := by
    rw [bill,Route.charge]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_sub _ _) (hm _ _ _)).trans
    apply (add_le_add (add_le_add (travel_abs _ _ _ _ _) (hm _ _ _)) le_rfl).trans
    unfold D
    linarith
  refine ⟨hc.trans (by linarith),fun u hu => ?_⟩
  have ht : (after u-a.1).toNat ≤ f.layers := by
    have := hu.2.2
    cases u <;> simp only [Vertex.height,after] at * <;> omega
  have ht' : |toVertex Λ ω.1 ((l.route a).site ω) a.1 u| ≤ f.layers*D+D := by
    rw [toVertex]
    apply (abs_sub _ _).trans
    apply add_le_add
    · exact (travel_abs _ _ _ _ _).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hd)
    · cases u with
      | site => simpa [overhead] using hd
      | mid =>
        simp only [overhead,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
        unfold D
        linarith [abs_nonneg (v Λ*(tau Λ:ℝ)),Nat.cast_nonneg (α := ℝ) Λ]
  have hf := hu.fraction_range (layers_pos h)
  have hs : |fraction f a u * bill Λ r l a ω| ≤ |bill Λ r l a ω| := by
    rw [abs_mul,abs_of_nonneg hf.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hf.2
  rw [GAt]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) hs).trans
  linarith [hm l a ω]

theorem Small.abs (h : Small Λ F β) : Small Λ (fun ω => |F ω|) β :=
  ⟨⟨continuous_abs.measurable.comp h.meas,h.int.abs⟩,by simpa using h.bound⟩

def variation (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (t : Label f) (b : Point)
    (ω : Inputs) :=
  |remainder Λ r l a ω - remainder Λ r t b ω| +
    ((l.route a).defect Λ a.1 f.layers ω + |bill Λ r l a ω|) +
    ((t.route b).defect Λ b.1 f.layers ω + |bill Λ r t b ω|)

theorem variation_small (hΛ : 0 < Λ) (h : Scale f n m) (hb : b ∈ box f a R)
    (hr : r.mean Λ ≤ β) (hl : l.road.mean Λ ≤ β) (ht : t.road.mean Λ ≤ β) :
    Small Λ (variation Λ r l a t b) (((R+1)*120600+241204)*β) := by
  have h₁ := (compare_marks hΛ h hb hr hl ht).abs
  have h₂ := (small_defect hΛ ((l.route_budget hΛ a).le.trans hl)).add (bill_small hΛ h hr hl a).abs
  have h₃ := (small_defect hΛ ((t.route_budget hΛ b).le.trans ht)).add (bill_small hΛ h hr ht b).abs
  exact ((h₁.add h₂).add h₃).mono (by linarith)

theorem variation_bound (hΛ : 0 < Λ) (hf : 0 < f.layers) (r : Rule f)
    (l : Label f) (a : Point) (t : Label f) (b : Point) :
    ∀ᵐ ω ∂inputs Λ, ∀ u v, l.Visits a ω u → t.Visits b ω v →
      |(correction Λ u ω.1-GAt Λ r l a u ω)-(correction Λ v ω.1-GAt Λ r t b v ω)| ≤
        variation Λ r l a t b ω := by
  filter_upwards [interpolated_error hΛ hf r l a,interpolated_error hΛ hf r t b]
    with ω hx hy u v hu hv
  rw [variation,abs_le]
  have h := abs_le.mp (hx u hu)
  have h' := abs_le.mp (hy v hv)
  constructor <;> linarith [le_abs_self (remainder Λ r l a ω-remainder Λ r t b ω),
    neg_le_abs (remainder Λ r l a ω-remainder Λ r t b ω)]

end
end KPZ.Local
