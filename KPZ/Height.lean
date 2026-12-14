module

public import KPZ.WordBound

@[expose] public section

namespace KPZ

open MeasureTheory Real Filter
open scoped NNReal ENNReal
noncomputable section

def seed (x : ℤ) (ω : Slice) : ℕ := ⨆ B, best (ω B) x

def height (x : ℤ) (ω : Slice) : ℕ := ⨆ B, evolve 1 (fun _ => 0) (ω B) x

theorem height_reversal (x : ℤ) : height x = seed x ∘ reverse := by
  funext ω
  simp [height,seed,Function.comp,reverse,best]

@[fun_prop] theorem measurable_seed (x : ℤ) : Measurable (seed x) :=
  Measurable.iSup fun B => (show Measurable (fun r => best r x) from
    .of_discrete).comp (measurable_pi_apply B)

@[fun_prop] theorem measurable_height (x : ℤ) : Measurable (height x) := by
  rw [height_reversal]
  exact (measurable_seed x).comp (reverse_clocks 0).measurable

theorem duality (t : ℝ≥0) (x : ℤ) : (clocks t).map (height x) = (clocks t).map (seed x) := by
  rw [height_reversal, ← Measure.map_map (measurable_seed x) (reverse_clocks t).measurable,
    (reverse_clocks t).map_eq]

variable {ω : Slice} {x : ℤ}

theorem FiniteDepth.bddAbove (h : FiniteDepth ω x) :
    BddAbove (Set.range fun B => best (ω B) x) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,?_⟩
  rintro _ ⟨B,rfl⟩
  exact (best_le_depth _ _).trans (hn B)

theorem FiniteDepth.le_seed (h : FiniteDepth ω x) (B : Box) :
    best (ω B) x ≤ seed x ω := le_ciSup h.bddAbove B

theorem FiniteDepth.attained (h : FiniteDepth ω x) :
    ∃ B w, Path (ω B) x w ∧ score w = seed x ω := by
  obtain ⟨B,hB⟩ := Nat.sSup_mem (Set.range_nonempty _) h.bddAbove
  obtain ⟨w,p,e⟩ := best_attained (ω B) x
  exact ⟨B,w,p,e.symm.trans hB⟩

theorem FiniteDepth.stabilizes (h : FiniteDepth ω x) (hc : Consistent ω) :
    ∃ n : ℕ, ∀ B : Box, window x n ⊆ B → best (ω B) x = seed x ω := by
  obtain ⟨n,hn⟩ := id h
  refine ⟨n,fun B hb => le_antisymm (h.le_seed B) (ciSup_le fun A => ?_)⟩
  obtain ⟨w,p,e⟩ := best_attained (ω (A ∪ B)) x
  apply (best_mono (hc.sublist (Finset.subset_union_left (s₂ := B))) x).trans
  rw [e, ← hc B (A ∪ B) Finset.subset_union_right]
  apply Path.le_best
  apply p.localize
  intro y hy
  exact hb (mem_window.mpr ((mem_window.mp hy).trans (p.le_depth.trans (hn _))))

theorem height_stabilizes (t : ℝ≥0) :
    ∀ᵐ ω ∂clocks t, ∀ x, ∃ n : ℕ, ∀ B : Box, window x n ⊆ B →
      evolve (1 : ℕ) (fun _ => 0) (ω B) x = height x ω := by
  have hr := (reverse_clocks t).quasiMeasurePreserving
  filter_upwards [hr.ae (finite_depth t), hr.ae (clocks_consistent t)] with ω h hc
  intro x
  simpa [best,reverse,height_reversal,Function.comp] using (h x).stabilizes hc

theorem seed_exp_bound (t : ℝ≥0) (x : ℤ) {z : ℝ} (hz : 0 ≤ z) :
    ∫⁻ ω, ENNReal.ofReal (exp (z * seed x ω)) ∂clocks t ≤
      ENNReal.ofReal (exp (branching z * t)) := by
  apply le_trans _ (depthExp_bound t x hz)
  apply lintegral_mono_ae
  filter_upwards [finite_depth t] with ω h
  obtain ⟨B,w,p,e⟩ := (h x).attained
  unfold depthExp
  apply le_iSup_of_le B
  rw [← e]
  exact ENNReal.ofReal_le_ofReal (exp_monotone (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (p.le_best.trans (best_le_depth _ _))) hz))

theorem seed_exp_integrable (t : ℝ≥0) (x : ℤ) {z : ℝ} (hz : 0 ≤ z) :
    Integrable (fun ω => exp (z * seed x ω)) (clocks t) := by
  refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [norm_of_nonneg (exp_pos _).le]
  exact (seed_exp_bound t x hz).trans_lt ENNReal.ofReal_lt_top

theorem seed_pow_integrable (t : ℝ≥0) (x : ℤ) (k : ℕ) :
    Integrable (fun ω => (seed x ω : ℝ)^k) (clocks t) := by
  apply ((seed_exp_integrable t x zero_le_one).mul_const (k.factorial : ℝ)).mono'
    (by fun_prop)
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_of_nonneg (by positivity), one_mul]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mp
    (pow_div_factorial_le_exp _ (by positivity) _)

theorem height_pow_integrable (t : ℝ≥0) (x : ℤ) (k : ℕ) :
    Integrable (fun ω => (height x ω : ℝ)^k) (clocks t) := by
  rw [height_reversal]
  exact (reverse_clocks t).integrable_comp_of_integrable (seed_pow_integrable t x k)

end
end KPZ
