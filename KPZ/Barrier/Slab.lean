module

public import KPZ.Barrier.Shape

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields

variable {n i j k l : ℕ} {ω : Sample n} {Z : Zone}
  {P : Track} {x y z : ℤ} {a b : ℝ} {A B : Box}

def slab (i j : ℕ) (ω : Sample n) := collapse (part i (j-i) ω)

theorem slab_law (hij : i ≤ j) (hj : j ≤ n) :
    MeasurePreserving (slab i j) (grid 1 n) (clocks (j-i:ℕ)) := by
  change MeasurePreserving (collapse ∘ part i (j-i)) (grid 1 n) (clocks (j-i:ℕ))
  simpa only [mul_one] using
    ((collapse_grid 1 (j-i)).comp (part_grid 1 (show i+(j-i) ≤ n by omega)))

theorem slab_consistent (h : Coherent ω) (hij : i ≤ j) (hj : j ≤ n) :
    Consistent (slab i j ω) := by
  apply collapse_consistent
  intro u
  rw [part_apply (show i+(j-i) ≤ n by omega)]
  exact h _

@[simp] theorem slab_zero (ω : Sample n) (i : ℕ) (B : Box) : slab i i ω B = [] := by
  simp [slab,collapse,slices]

theorem slab_succ (hij : i ≤ j) (hj : j < n) (ω : Sample n) (B : Box) :
    slab i (j+1) ω B = slab i j ω B ++ ω ⟨j,hj⟩ B := by
  unfold slab
  rw [Nat.succ_sub hij,part_add (show i+(j-i)+1 ≤ n by omega),
    collapse_append,Nat.add_sub_of_le hij,join]
  congr 1
  simp [collapse,slices,List.ofFn_succ,part_apply (show j+1 ≤ n from hj)]

theorem slab_add (hik : i ≤ k) (hkj : k ≤ j) (hj : j ≤ n) (ω : Sample n) (B : Box) :
    slab i j ω B = slab i k ω B ++ slab k j ω B := by
  unfold slab
  rw [show j-i=(k-i)+(j-k) by omega,part_add (show i+(k-i)+(j-k) ≤ n by omega),
    collapse_append,Nat.add_sub_of_le hik,join]

theorem Walk.leg (h : Walk Z ω i j P) (hc : Coherent ω) (hij : i ≤ j) (hj : j ≤ n) :
    ∃ m : ℕ, Leg (slab i j ω Z.domain) (P.site i) (P.site j) m ∧
      charge P i j = speed*span i j - m := by
  induction j,hij using Nat.le_induction with
  | base => exact ⟨0,Leg.wait _ _,by simp [charge,span]⟩
  | succ j hij ih =>
    obtain ⟨m,hm,he⟩ := ih (h.sub le_rfl (Nat.le_succ _)) (by omega)
    obtain ⟨_,hj',l,hl,he'⟩ := h.2 j hij (Nat.lt_succ_self _)
    have hs := (hc ⟨j,hj'⟩).sublist (Finset.inter_subset_left (s₁ := Z.domain)
      (s₂ := band (P.site j) Z.radius))
    refine ⟨m+l,by rw [slab_succ hij hj']; exact hm.append (hl.mono hs),?_⟩
    unfold charge span at *
    push_cast
    linarith

theorem in_view {ω : Slice} (hc : Consistent ω) {x : ℤ} (h : x ∈ ω B) : x ∈ B := by
  have he : x ∈ restrict B (ω B) := by rwa [hc B B le_rfl]
  simpa [restrict,h] using he

theorem start_site {r : History} {p : List Move} (hr : ∀ z ∈ r, z ∈ B)
    (hp : Path r x p) (he : endpoint x p ∈ B) : x ∈ B := by
  induction hp with
  | nil => exact he
  | skip _ _ ih => exact ih (fun z hz => hr _ (List.mem_cons_of_mem _ hz)) he
  | act => exact hr _ List.mem_cons_self

theorem view_inter {ω : Slice} (hc : Consistent ω) (A B : Box) :
    ω (A ∩ B) = restrict B (ω A) := by
  rw [← hc (A ∩ B) A Finset.inter_subset_left]
  apply List.filter_congr
  intro x hx
  simp [in_view hc hx]

theorem path_view {ω : Slice} (hc : Consistent ω) {p : List Move} (hp : Path (ω A) x p)
    (hB : window x p.length ⊆ B) : Leg (ω B) x (endpoint x p) (score p) := by
  have h := hp.localize hB
  rw [← view_inter hc] at h
  exact (show Leg (ω (A ∩ B)) x (endpoint x p) (score p) from
    ⟨p,h,rfl,le_rfl⟩).mono (hc.sublist Finset.inter_subset_right)

end
end KPZ.Barrier
