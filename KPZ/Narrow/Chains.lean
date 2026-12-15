module

public import KPZ.Narrow.Price
public import KPZ.Savings.Collisions

@[expose] public section

namespace KPZ.Narrow

open MeasureTheory Set Filter Penalty Road Local Junction KPZ.Lattice
open scoped Classical
noncomputable section

variable {x y z : Point} {f : Point → ℝ} {w : List Point}
  {c : Setup} {J P T : ℕ} {ω : Inputs} {K A : ℝ}

open Comparison Savings

variable {n : ℕ}

theorem chain_length (h : Chain n w) (hx : x.1 ≤ n) (hy : x.2 ≤ n)
    (he : ∀ y ∈ w, x.1 ≤ y.1 ∧ x.2 ≤ y.2) :
    (Lattice.length x w:ℤ) + x.1 + x.2 ≤ 2*(n:ℤ) := by
  induction w generalizing x with
  | nil => simp only [Lattice.length,Int.natCast_zero]; omega
  | cons z w ih =>
    have hh := (List.pairwise_cons.mp h.2)
    have hz := (Finset.mem_Icc.mp (h.1 z (by simp))).2
    have hx' : z.1 ≤ n := hz.1
    have hy' : z.2 ≤ n := hz.2
    have hc := ih ⟨fun y h => ‹Chain n (z::w)›.1 _ (List.mem_cons_of_mem _ h),hh.2⟩
      hx' hy' (fun y hy => ⟨(hh.1 _ hy).1,(hh.1 _ hy).2.1⟩)
    have ht := he z (by simp)
    simp only [Lattice.length,step]
    omega

theorem chain_tour (h : Chain n w) : Tour 0 (2*n) w.toFinset := by
  have hh := chain_length (x := 0) h (by simp) (by simp)
    (fun y hy => (Finset.mem_Icc.mp (h.1 y hy)).1)
  apply (tour_list _ _).mono
  simp only [Prod.fst_zero,Prod.snd_zero] at hh
  omega

namespace Grid

variable (g : Narrow.Grid)

def count (n : ℕ) := 2*(n/g.q)+1
def last (n : ℕ) : Point := (g.count n,n/g.q)
def gain (c : Setup) (P T : ℕ) (A : ℝ) (ω : Inputs) (x : Point) :=
  high A (c.saving P T (g.site x) ω)

theorem last_cone (n : ℕ) : Cone 0 (g.last n) := by
  simp only [Cone,last,count,Prod.fst_zero,Prod.snd_zero,abs_le]
  omega

theorem limits (h : x ∈ Finset.Icc (0,0) ((n:ℤ),(n:ℤ))) :
    Later 0 (g.block x) ∧ Follows (g.block x) (g.last n) := by
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp h
  have h₁ := g.block_later (x := 0) (y := x) ha.1 ha.2
  have h₂ := g.block_later (x := x) (y := (n,n)) hb.1 hb.2
  refine ⟨by rw [show g.block 0 = 0 by ext <;> simp [block]] at h₁; exact h₁,?_⟩
  simp only [Follows,Later,last,count,block,Int.natCast_add,Int.natCast_mul,
    Nat.cast_ofNat,Int.natCast_one,Int.natCast_ediv] at h₂ ⊢
  omega

variable {g : Narrow.Grid} (h : Conditions g c J P T K A ω)

include h

theorem ordered_sum (he : ∀ u ∈ w, Later 0 (g.block u) ∧ Follows (g.block u) y)
    (ho : w.Pairwise (fun a b => Follows (g.block a) (g.block b)))
    (hx : Cone 0 x) (hl : Later x y) (hw : ∀ u ∈ w, Later x (g.block u)) :
    (w.map (g.gain c P T A ω)).sum ≤
      g.price c P T K A ω x - g.price c P T K A ω y := by
  induction w generalizing x with
  | nil => rw [List.map_nil,List.sum_nil]; exact sub_nonneg.mpr (h.mono hx hl)
  | cons z w ih =>
    have hz := he z (by simp)
    have hx' := hw z (by simp)
    obtain ⟨hp,ho'⟩ := List.pairwise_cons.mp ho
    have hstep := h.mono hx hx'
    rw [List.map_cons,List.sum_cons]
    cases w with
    | nil =>
      have hb := h.saving hz.1.cone hz.2 (g.site_middle z)
      rw [List.map_nil,List.sum_nil]
      unfold gain
      linarith only [hb,hstep]
    | cons a l =>
      have ha := hp a (by simp)
      have hb := h.saving hz.1.cone ha (g.site_middle z)
      have ha' := he a (by simp)
      have hh : ∀ u ∈ a::l, Later (g.block a) (g.block u) := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl|hu
        · simp [Later]
        exact ((List.pairwise_cons.mp ho').1 _ hu).1
      have ht := ih (fun u hu => he u (List.mem_cons_of_mem _ hu)) ho' ha'.1.cone ha'.2.1 hh
      change g.price c P T K A ω (g.block a) + g.gain c P T A ω z ≤ _ at hb
      linarith only [hb,ht,hstep]

theorem retained_price (hw : Chain n w) :
    ∑ x ∈ retained g.q (g.gain c P T A ω) w.toFinset, g.gain c P T A ω x ≤
      g.price c P T K A ω 0 - g.price c P T K A ω (g.last n) := by
  let f := g.gain c P T A ω
  let l := w.filter fun y => decide (isolated g.q f y)
  have he : retained g.q f w.toFinset = l.toFinset := List.filter_toFinset _ _
  have hp : ∀ u ∈ l, Later 0 (g.block u) ∧ Follows (g.block u) (g.last n) :=
    fun u hu => g.limits (hw.1 u (List.mem_filter.mp hu).1)
  rw [he,List.sum_toFinset _ (hw.nodup.filter _)]
  refine ordered_sum h hp ?_ (Cone.refl _) ?_ (fun u hu => (hp u hu).1)
  · apply (hw.2.filter (fun y => decide (isolated g.q f y))).imp_of_mem
    intro a b ha hb hab
    have hd := retained_apart g.q f w.toFinset
    rw [he] at hd
    exact g.block_follows hab.1 hab.2.1 (hd (List.mem_toFinset.mpr ha)
      (List.mem_toFinset.mpr hb) hab.2.2)
  have := Int.ediv_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg g.q)
  simp only [Later,last,count,Prod.fst_zero,Prod.snd_zero]
  omega

end Grid

end
end KPZ.Narrow
