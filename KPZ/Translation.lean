module

public import KPZ.Height

@[expose] public section

namespace KPZ
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section

def boxes (e : ℤ ≃ ℤ) : Box ≃ Box where
  toFun B := B.map e.toEmbedding
  invFun B := B.map e.symm.toEmbedding
  left_inv B := by ext; simp [Finset.mem_map_equiv]
  right_inv B := by ext; simp [Finset.mem_map_equiv]

theorem map_words (e : ℤ ≃ ℤ) {n : ℕ} {B : Box} {r : History} (h : r ∈ words B n) :
    r.map e ∈ words (boxes e B) n := by
  rw [mem_words] at h ⊢
  refine ⟨by simpa using h.1,?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact Finset.mem_map_of_mem e.toEmbedding (h.2 j hj)

theorem relabel_historyLaw (e : ℤ ≃ ℤ) (B : Box) (t : ℝ≥0) :
    MeasurePreserving (List.map e.symm) (historyLaw (boxes e B) t) (historyLaw B t) := by
  refine ⟨.of_discrete, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf .of_discrete, history_integral, history_integral]
  refine tsum_congr fun n => ?_
  have eq : (boxes e B).card = B.card := Finset.card_map e.toEmbedding
  rw [eq]
  congr 1
  refine Finset.sum_bij' (fun r _ => r.map e.symm) (fun r _ => r.map e) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    have h := map_words e.symm hr
    change r.map e.symm ∈ words ((boxes e).symm (boxes e B)) n at h
    simpa using h
  · exact fun _ hr => map_words e hr
  · intro r _; simp
  · intro r _; simp
  · exact fun _ _ => rfl

def relabel (e : ℤ ≃ ℤ) (ω : Slice) (B : Box) := (ω (boxes e B)).map e.symm

theorem relabel_clocks (e : ℤ ≃ ℤ) (t : ℝ≥0) :
    MeasurePreserving (relabel e) (clocks t) (clocks t) := by
  apply clocks_of_views
  · filter_upwards [clocks_consistent t] with ω h
    intro A B hab
    unfold relabel
    have sub : boxes e A ⊆ boxes e B := Finset.map_subset_map.mpr hab
    rw [← h _ _ sub]
    simp only [restrict, List.filter_map]
    congr 2
    funext i
    simp [boxes,Finset.mem_map_equiv]
  · exact fun B => (relabel_historyLaw e B t).comp (clocks_in t _)

theorem best_shift (r : History) (x y : ℤ) :
    best (r.map (Equiv.addRight y).symm) x = best r (x+y) := by
  induction r generalizing x with
  | nil => rfl
  | cons i r ih =>
    simp only [best, List.map_cons, List.reverse_cons, evolve_last, deposit] at *
    simp_rw [ih]
    simp [show i + -y = x ↔ i = x+y by omega, show x - 1 + y = x + y - 1 by omega,
      show x + 1 + y = x + y + 1 by omega]

theorem seed_shift (ω : Slice) (x y : ℤ) :
    seed x (relabel (Equiv.addRight y) ω) = seed (x+y) ω := by
  unfold seed relabel
  simp_rw [best_shift]
  exact (boxes (Equiv.addRight y)).iSup_comp (g := fun B => best (ω B) (x+y))

theorem seed_stationary (t : ℝ≥0) (x : ℤ) :
    (clocks t).map (seed x) = (clocks t).map (seed 0) := by
  have he : seed x = seed 0 ∘ relabel (Equiv.addRight x) := by
    funext ω; simp [seed_shift]
  have hp := relabel_clocks (Equiv.addRight x) t
  rw [he, ← Measure.map_map (measurable_seed _) hp.measurable, hp.map_eq]

end
end KPZ
