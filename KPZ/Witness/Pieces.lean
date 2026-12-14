module

public import KPZ.Witness.Many
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace KPZ.Witness

open MeasureTheory Filter
open scoped ENNReal
noncomputable section

variable {X Y : Type*}

def total (f : Y → ℝ) (w : List Y) := (w.map f).sum

theorem total_append (f : Y → ℝ) (u v : List Y) :
    total f (u ++ v) = total f u + total f v := by
  simp [total]

def Detects (raw : Y → X) (f : Y → ℝ) (r : ℝ) (T : Test X) (a : ℕ) (w : List Y) :=
  ∀ u t v : List Y, w = u ++ t ++ v → total f t < -r → T (a+u.length) (t.map raw)

inductive Pieces (raw : Y → X) (f : Y → ℝ) (r : ℝ) (A : Label → Test X) :
    ℕ → Label → ℕ → List Y → Prop
  | last {z a w} : Detects raw f r (A z) a w → Pieces raw f r A 0 z a w
  | cut {z z' a N u v} :
    Detects raw f r (A z) a u → (total f u < r → A z a (u.map raw)) → Near z z' →
    Pieces raw f r A N z' (a+u.length) v → Pieces raw f r A (N+1) z a (u++v)

variable {raw : Y → X} {f : Y → ℝ} {r : ℝ} {T : Test X} {a : ℕ} {w : List Y}

theorem first_deficit (hr : 0 < r) (hf : ∀ y ∈ w, -r ≤ f y) (h : total f w < -r) :
    ∃ k < w.length, -2*r ≤ total f (w.take (k+1)) ∧ total f (w.take (k+1)) < -r := by
  have ht : ∃ k, total f (w.take k) < -r := ⟨w.length,by simpa using h⟩
  have hk := Nat.find_spec ht
  have hl : Nat.find ht ≤ w.length := Nat.find_min' ht (by simpa using h)
  have hp : 0 < Nat.find ht := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,List.take_zero] at hk
    simp [total] at hk
    linarith
  obtain ⟨k,he⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [he] at hk hl
  have hu : -r ≤ total f (w.take k) := le_of_not_gt (Nat.find_min ht (by omega))
  refine ⟨k,hl,?_,hk⟩
  rw [List.take_succ_eq_append_getElem hl,total_append]
  simpa [total,two_mul] using
    (show -2*r ≤ total f (w.take k) + f w[k] by linarith [hf _ (List.getElem_mem hl)])

theorem Detects.count (h : Detects raw f r T a w) (hr : 0 < r) (hf : ∀ y ∈ w, -r ≤ f y) :
    ∃ n : ℕ, Ordered (List.replicate n T) a (w.map raw) ∧ -r - 2*r*n ≤ total f w := by
  induction hn : w.length using Nat.strong_induction_on generalizing a w with
  | ind n ih =>
    by_cases he : total f w < -r
    · obtain ⟨k,hk,hlo,hhi⟩ := first_deficit hr hf he
      let u := w.take (k+1)
      let v := w.drop (k+1)
      have hw : w = u++v := (List.take_append_drop _ _).symm
      have hT : T a (u.map raw) := h [] u v (by simpa using hw) hhi
      have hv : Detects raw f r T (a+u.length) v := by
        intro x t y hxy ht
        have hm : w = (u++x)++t++y := by rw [hw,hxy]; simp [List.append_assoc]
        simpa [add_assoc] using h (u++x) t y hm ht
      have hlen : v.length < n := by unfold v; rw [List.length_drop]; omega
      have hfv : ∀ y ∈ v, -r ≤ f y := fun y hy => hf y
        (by rw [hw]; exact List.mem_append_right _ hy)
      obtain ⟨m,ho,hl⟩ := ih v.length hlen hv hfv rfl
      refine ⟨m+1,?_,?_⟩
      · rw [List.replicate_succ]
        exact ⟨u.map raw,v.map raw,by rw [hw,List.map_append],hT,by simpa using ho⟩
      · rw [hw,total_append,Nat.cast_succ]
        change -2*r ≤ total f u at hlo
        linarith
    · exact ⟨0,trivial,by simpa using le_of_not_gt he⟩

theorem Detects.count_full (h : Detects raw f r T a w) (hr : 0 < r) (hf : ∀ y ∈ w, -r ≤ f y)
    (hfull : total f w < r → T a (w.map raw)) :
    ∃ n : ℕ, Ordered (List.replicate n T) a (w.map raw) ∧ r - 4*r*n ≤ total f w := by
  obtain ⟨n,ho,hn⟩ := h.count hr hf
  rcases n with _|m
  · by_cases he : total f w < r
    · refine ⟨1,⟨_,[],(List.append_nil _).symm,hfull he,trivial⟩,?_⟩
      simp only [Nat.cast_zero,Nat.cast_one] at *
      linarith
    · exact ⟨0,ho,by simpa using le_of_not_gt he⟩
  · refine ⟨m+1,ho,?_⟩
    rw [Nat.cast_succ] at *
    linarith [mul_nonneg hr.le (Nat.cast_nonneg m)]

variable {A : Label → Test X} {N : ℕ} {z : Label}

theorem Pieces.count (h : Pieces raw f r A N z a w) (hr : 0 < r) (hf : ∀ y ∈ w, -r ≤ f y)
    (hA : ∀ x, Extensible (A x)) :
    ∃ l m, l ∈ itineraries z N ∧ m.length = N+1 ∧
      Ordered (plan A l m) a (w.map raw) ∧ (N-1 : ℝ)*r - 4*r*m.sum ≤ total f w := by
  induction h with
  | @last z a w h =>
    obtain ⟨n,ho,hn⟩ := h.count hr hf
    refine ⟨[z],[n],by simp [itineraries],rfl,by simpa [plan] using ho,?_⟩
    simp only [Nat.cast_zero,List.sum_cons,List.sum_nil,Nat.add_zero]
    linarith [mul_nonneg hr.le (Nat.cast_nonneg n)]
  | @cut z z' a N u v hu hfull hz hv ih =>
    obtain ⟨n,ho,hn⟩ := hu.count_full hr (fun y hy => hf y (List.mem_append_left _ hy)) hfull
    obtain ⟨l,m,hl,hm,hv',he⟩ := ih (fun y hy => hf y (List.mem_append_right _ hy))
    refine ⟨z::l,n::m,?_,by simp [hm],?_,?_⟩
    · rw [itineraries]
      exact Finset.mem_biUnion.mpr ⟨z',mem_neighbors.mpr hz,Finset.mem_image.mpr ⟨l,hl,rfl⟩⟩
    · rw [plan,List.map_append]
      refine ho.append ?_ (by simpa using hv')
      intro T hT
      obtain ⟨x,rfl⟩ := mem_plan hT
      exact hA x
    · rw [total_append,List.sum_cons,Nat.cast_succ,Nat.cast_add]
      linarith

theorem Pieces.many (h : Pieces raw f r A N z a w) (hr : 0 < r) (hf : ∀ y ∈ w, -r ≤ f y)
    (hA : ∀ x, Extensible (A x)) (hN : 4 ≤ N) (hcost : total f w < N*r/2) :
    Many A z N (N/16) a (w.map raw) := by
  obtain ⟨l,m,hl,hm,ho,he⟩ := h.count hr hf hA
  obtain ⟨hl',hz,hc⟩ := mem_itineraries.mp hl
  refine ⟨l,m,hl',hz,hc,hm,?_,ho⟩
  have ht : N < 16*m.sum := by
    have h₄ : (4 : ℝ) ≤ N := by exact_mod_cast hN
    have h₅ : (N : ℝ) < 16*m.sum := by
      apply lt_of_mul_lt_mul_left _ hr.le
      linarith [mul_le_mul_of_nonneg_left h₄ hr.le]
    exact_mod_cast h₅
  omega

end
end KPZ.Witness
