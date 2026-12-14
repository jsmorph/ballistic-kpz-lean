module

public import KPZ.Trace.Tube

@[expose] public section

namespace KPZ.Trace

open MeasureTheory Filter Set Penalty Road Junction Hull Panels
open scoped NNReal Classical
noncomputable section

variable {f : Filter ℕ} {C : ℕ → Setup} {X : ℕ → Inputs → ℤ → ℤ}
  {Z : ℕ → Point → Inputs → ℝ} {W : ℕ → ℝ} {D d T N K P : ℕ} {b M ε η U : ℝ}

theorem NoSlow.no_frequent (h : NoSlow f C P X Z W) (hb : PathBounds f C X d D)
    (hx : ∃ x ∈ attainable f C P, (D:ℝ)+2 < |x.1|) (hK : 0 < K) (hu : 0 < U) :
    ∃ δ > (0:ℝ), ∃ A : ℕ, ∀ᶠ n in f, ∀ r : ℕ, 0 < r → A ≤ r → (r:ℝ) ≤ U*W n →
      ¬Frequent (inputs (C n).Λ) (Z n) δ r := by
  obtain ⟨δ,hd,A,ha⟩ := h.movement hK (by positivity : 0 < (D:ℝ)+2) hx hu one_pos
    (by norm_num : (0:ℝ) < 1/4)
  refine ⟨δ,hd,A,?_⟩
  filter_upwards [ha,hb (1/4) (by norm_num)] with n hn hln r hr hr' hw hf
  obtain ⟨N,hN,h₁,h₂⟩ := ((eventually_gt_atTop 0).and
    (hln.and (hn r hr hr' hw hf))).exists
  have he := (measureReal_union_le _ _).trans (add_le_add h₁ h₂)
  have hu : (1:ℝ) ≤ 1/4 + 1/4 := by
    apply (probReal_univ (μ := inputs (C n).Λ)).ge.trans
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans he
    intro ω _
    by_cases hp : Panels.movement (C n) (X n ω) N (K*r) ≤ D*N
    · right
      change Panels.movement (C n) (X n ω) N (K*r) < ((D:ℝ)+2-1)*N
      linarith only [hp,Nat.cast_pos (α := ℝ) |>.mpr hN]
    exact Or.inl fun h => hp (h.2 _)
  norm_num at hu

theorem speed_cap (hs : ∀ x ∈ attainable f C P, |x.1| ≤ (D:ℝ)+2) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x ∈ attainable f C P, |x.1| ≤ M) ∧
      (∀ b : ℝ, 0 < b → b < M → ∃ x ∈ attainable f C P, b < |x.1|) := by
  let V := insert (0:ℝ) ((fun x : ℝ × ℝ => |x.1|) '' attainable f C P)
  have h₀ : (0:ℝ) ∈ V := mem_insert _ _
  have hv : BddAbove V := by
    refine ⟨(D:ℝ)+2,?_⟩
    rintro x (rfl|⟨y,hy,rfl⟩)
    · positivity
    exact hs _ hy
  refine ⟨sSup V,le_csSup hv h₀,fun x hx => le_csSup hv (mem_insert_of_mem _
    (mem_image_of_mem _ hx)),?_⟩
  intro b hb hM
  obtain ⟨x,hx,hb'⟩ := exists_lt_of_lt_csSup (Set.nonempty_of_mem h₀) hM
  rcases hx with rfl|⟨y,hy,rfl⟩
  · exact (hb.not_ge hb'.le).elim
  exact ⟨y,hy,hb'⟩

theorem NoSlow.near_cap (h : NoSlow f C P X Z W)
    (hs : ∀ b : ℝ, 0 < b → b < M → ∃ x ∈ attainable f C P, b < |x.1|)
    (hK : 0 < K) (hu : 0 < U) (he : 0 < ε) (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∃ A : ℕ, ∀ᶠ n in f, ∀ r : ℕ, 0 < r → A ≤ r → (r:ℝ) ≤ U*W n →
      Frequent (inputs (C n).Λ) (Z n) δ r →
      ∀ᶠ N : ℕ in atTop, (inputs (C n).Λ).real
        {ω | Panels.movement (C n) (X n ω) N (K*r) < (M-ε)*N} ≤ η := by
  by_cases hM : M ≤ ε
  · refine ⟨1,one_pos,1,Eventually.of_forall fun n r _ _ _ _ =>
      Eventually.of_forall fun N => ?_⟩
    have hne (ω) : ¬Panels.movement (C n) (X n ω) N (K*r) < (M-ε)*N := by
      apply not_lt.mpr
      apply le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hM) (Nat.cast_nonneg _))
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    simpa [hne] using hη.le
  have hp : 0 < M-ε/2 := by linarith
  have h' := h.movement hK hp (hs _ hp (by linarith)) hu (half_pos he) hη
  rwa [show M-ε/2-ε/2 = M-ε by ring] at h'

end
end KPZ.Trace
