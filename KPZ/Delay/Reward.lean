module

public import KPZ.Delay.Interleaving

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {d j : ℤ} {k l M : ℕ} {p q r a c u v s t w : History} {i : Bool} {b : ℝ} {B : Box}

def Earn (M : ℕ) (d : ℤ) (b : ℝ) (p w q : History) :=
  ∀ P Q, restrict (window 0 M) P = p → restrict (window 0 M) Q = q →
    maximum d b (p ++ (restrict (window 0 M) w ++ q)) + 1/2 ≤
      lagged d b (relabel M d b [] (P ++ (w ++ Q)))

theorem earned (h : First d i j (p ++ restrict (window 0 M) u)
      (restrict (window 0 M) (s ++ t ++ v) ++ q) k l)
    (hb : Favor d i (p ++ (restrict (window 0 M) w ++ q)) b)
    (hw : w = u ++ j::(s ++ extra M::(t ++ extra M::v)))
    (hd : 0 < d) (hj : j ∈ window 0 M) (hy : neighbor i j ∈ window 0 M)
    (h₁ : j ∉ s ++ t) (h₂ : neighbor i j ∉ s ++ t) : Earn M d b p w q := by
  intro P Q hP hQ
  subst w p q
  simp only [List.append_assoc,List.cons_append,restrict_append,restrict_cons,
    extra_out,hj,↓reduceIte] at h hb ⊢
  have he : First d i j (restrict (window 0 M) (P ++ u))
      (restrict (window 0 M) (s ++ t) ++ restrict (window 0 M) (v ++ Q)) k l := by
    simpa only [restrict_append,List.append_assoc]
  have hf := he.gain (b := b) (q := s) (s := t) (by simpa only [restrict_append,List.append_assoc])
    hd hj hy (fun g => h₁ (mem_restrict.mp g).1) (fun g => h₂ (mem_restrict.mp g).1)
  simpa only [List.append_assoc,restrict_append] using hf

theorem insert_reward (h : First d i j (p ++ a) (c ++ q) k l)
    (hb : Favor d i (p ++ ((a ++ j::c) ++ q)) b) (hd : 0 < d)
    (hj : j ∈ B) (hy : neighbor i j ∈ B) (hB : B ⊆ window 0 M)
    (hw : restrict (insert (extra M) B) w = restrict B a ++ j::extra M::extra M::restrict B c)
    (he : restrict (window 0 M \ B) (a ++ j::c) = restrict (window 0 M \ B) (restrict (window 0 M) w))
    (hf : Split B (window 0 M) (a ++ j::c)) (hg : Split B (window 0 M) (restrict (window 0 M) w)) :
    Hit d i j p (restrict (window 0 M) w) q ∧ Earn M d b p w q := by
  obtain ⟨u,v,s,t,hw,hu,hv,hs,ht⟩ := filter_double hw
  have h' : restrict (window 0 M) w =
      restrict (window 0 M) u ++ j::restrict (window 0 M) (s ++ t ++ v) := by
    simp only [hw,List.append_assoc,restrict_append,restrict_cons,hB hj,extra_out,↓reduceIte]
  have hr : ∀ x y, restrict (insert (extra M) B) x = restrict B y →
      restrict B y = restrict B (restrict (window 0 M) x) := by
    intro x y e
    rw [restrict_restrict hB,← restrict_restrict (Finset.subset_insert (extra M) B) x,e,
      restrict_restrict le_rfl]
  have hr₁ := hr _ _ hu
  have hr₂ : restrict B c = restrict B (restrict (window 0 M) (s ++ t ++ v)) := by
    apply hr
    rw [restrict_append,restrict_append,hs,ht,hv]
    rfl
  have ha : restrict B (a ++ j::c) = restrict B (restrict (window 0 M) w) := by
    rw [h',restrict_append,restrict_append,restrict_cons,restrict_cons,hr₁,hr₂]
  have hbest := hf.whole hg ha he p q
  unfold Favor at hb
  rw [hbest,hbest] at hb
  rw [h'] at he hg
  have hfirst := h.transfer hj hy hr₁ hr₂ he hf hg
  have hz : restrict (insert (extra M) B) (s ++ t) = [] := by rw [restrict_append,hs,ht]; rfl
  exact ⟨⟨_,_,k,l,h',hfirst⟩,earned hfirst hb hw hd (hB hj) (hB hy)
    (block_free hz (Finset.mem_insert_of_mem hj))
    (block_free hz (Finset.mem_insert_of_mem hy))⟩

end
end KPZ.Delay
