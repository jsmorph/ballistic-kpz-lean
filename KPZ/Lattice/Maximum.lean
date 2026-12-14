module

public import KPZ.Lattice.Bernoulli

@[expose] public section

namespace KPZ.Lattice

open MeasureTheory Penalty
open scoped Classical
noncomputable section

def ball (z : Point) (L : ℕ) : Finset Point :=
  Finset.Icc (z.1-L) (z.1+L) ×ˢ Finset.Icc (z.2-L) (z.2+L)

variable {S T : Finset Point} {z : Point} {L : ℕ} {f g : Point → ℝ}

theorem Tour.subset_ball (h : Tour z L T) : T ⊆ ball z L := by
  intro y hy
  have hh := h.near hy
  unfold step at hh
  simp only [ball,Finset.mem_product,Finset.mem_Icc]
  omega

def routes (S : Finset Point) (z : Point) (L : ℕ) :=
  S.powerset.filter (Tour z L)

theorem mem_routes : T ∈ routes S z L ↔ T ⊆ S ∧ Tour z L T := by
  simp [routes]

theorem routes_nonempty (S z L) : (routes S z L).Nonempty :=
  ⟨∅,mem_routes.mpr ⟨Finset.empty_subset _,.empty _ _⟩⟩

def maximum (S : Finset Point) (z : Point) (L : ℕ) (f : Point → ℝ) : ℝ :=
  (routes S z L).sup' (routes_nonempty S z L) fun T => ∑ y ∈ T, f y

theorem Tour.le_maximum (h : Tour z L T) (hs : T ⊆ S) (f : Point → ℝ) :
    ∑ y ∈ T, f y ≤ maximum S z L f :=
  Finset.le_sup' (fun T => ∑ y ∈ T, f y) (mem_routes.mpr ⟨hs,h⟩)

theorem maximum_le {b : ℝ} (h : ∀ T ⊆ S, Tour z L T → ∑ y ∈ T, f y ≤ b) :
    maximum S z L f ≤ b :=
  (Finset.sup'_le_iff _ _).mpr fun T ht => (mem_routes.mp ht).elim (h T)

theorem maximum_achieved (S z L f) :
    ∃ T ⊆ S, Tour z L T ∧ maximum S z L f = ∑ y ∈ T, f y := by
  obtain ⟨T,hT,he⟩ := Finset.exists_mem_eq_sup' (routes_nonempty S z L) (fun T => ∑ y ∈ T, f y)
  exact ⟨T,(mem_routes.mp hT).1,(mem_routes.mp hT).2,he⟩

theorem maximum_nonneg (S z L f) : 0 ≤ maximum S z L f := by
  simpa using (Tour.empty z L).le_maximum (Finset.empty_subset S) f

theorem maximum_mono (hs : S ⊆ T) (hf : ∀ y ∈ S, f y ≤ g y) (z L) :
    maximum S z L f ≤ maximum T z L g :=
  maximum_le fun _ ht h => (Finset.sum_le_sum fun y hy => hf y (ht hy)).trans
    (h.le_maximum (ht.trans hs) g)

theorem maximum_add (S z L f g) :
    maximum S z L (f+g) ≤ maximum S z L f + maximum S z L g := by
  apply maximum_le
  intro T ht h
  simp only [Pi.add_apply,Finset.sum_add_distrib]
  exact add_le_add (h.le_maximum ht _) (h.le_maximum ht _)

variable {Ω : Type*} [MeasurableSpace Ω] {Z : Point → Ω → ℝ}

theorem measurable_maximum (hZ : ∀ y ∈ S, Measurable (Z y)) (z L) :
    Measurable (fun ω => maximum S z L (fun y => Z y ω)) := by
  have h := Finset.measurable_sup' (routes_nonempty S z L)
    (f := fun T ω => ∑ y ∈ T, Z y ω)
    (fun _ ht => Finset.measurable_fun_sum _ fun y hy => hZ y ((mem_routes.mp ht).1 hy))
  exact (show (fun ω => maximum S z L (fun y => Z y ω)) =
    (routes S z L).sup' (routes_nonempty S z L) (fun T ω => ∑ y ∈ T, Z y ω)
    from funext fun ω => (Finset.sup'_apply (routes_nonempty S z L)
      (fun T ω => ∑ y ∈ T, Z y ω) ω).symm) ▸ h

end
end KPZ.Lattice
