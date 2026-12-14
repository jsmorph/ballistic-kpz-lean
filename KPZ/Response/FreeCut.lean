module

public import KPZ.Fields.EscapeStep

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Fields Intervals Calibration

variable {t N M : ℝ≥0} {a b : ℝ} {α A E F G D c R : ℝ}

/-- A free optimal path with a bounded displacement at time t. -/
def FreeCut (t N : ℝ≥0) (R : ℝ) (ξ : Timeline) : Prop :=
  ∃ y : ℤ, ∃ k : ℕ, Fields.radius t y ≤ R ∧ passageScore 0 y (ξ (0,t)) = ↑k ∧
    seed 0 (ξ (0,N)) ≤ k + seed y (ξ (t,N))

theorem cut_law (h : b-a = (t : ℝ)) :
    MeasurePreserving (fun ξ : Timeline => ξ (a,b)) process (clocks t) := by
  simpa [duration,h] using clock_law a b

theorem cut_depth (a b : ℝ) :
    ∀ᵐ ξ ∂process, ∀ i, FiniteDepth (ξ (a,b)) i :=
  (clock_law a b).quasiMeasurePreserving.ae (finite_depth _)

theorem cut_consistent (a b : ℝ) :
    ∀ᵐ ξ ∂process, Consistent (ξ (a,b)) :=
  (clock_law a b).quasiMeasurePreserving.ae (clocks_consistent _)

theorem seed_extend (hab : a ≤ b) (hb : b ≤ N) :
    ∀ᵐ ξ ∂process, ∀ x y (k : ℕ), passageScore x y (ξ (a,b)) = ↑k →
      k + seed y (ξ (b,N)) ≤ seed x (ξ (a,N)) := by
  filter_upwards [concat hab hb,cut_consistent a b,cut_consistent b N,
    cut_depth b N,cut_depth a N] with ξ hj h₁ h₂ h₃ h₄ x y k hk
  obtain ⟨B,w,p,he,hs⟩ := score_has_path hk
  rw [hj] at h₄ ⊢
  simpa [he,hs] using continue_path p h₁ h₂ (h₃ _) (h₄ x)

theorem free_terminal (ht : 0 < t) (hc : 0 < c) (hα : α ≤ 1/2) (hE : 0 ≤ E)
    (hd : E ≤ D * beta t) (hr : 1 + 2*D/lowerFactor c ≤ R) :
    ∀ᵐ ξ ∂process, Slab t c α E (ξ (0,t)) → FreeCut t t R ξ := by
  filter_upwards [cut_depth 0 t] with ξ hξ h
  obtain ⟨B,w,hp,hs⟩ := (hξ 0).attained
  let y := endpoint 0 w
  obtain ⟨k,hk,h₁⟩ := score_above ((Reversal.score_threshold (hξ 0) (y := y)).mpr
    ⟨B,w,hp,rfl,hs.ge⟩)
  refine ⟨y,k,?_,hk,h₁.trans (Nat.le_add_right _ _)⟩
  obtain ⟨hy,h₂⟩ := h.lower ht hc hα hE (y := y) (by simp [hk])
  have h₃ := (abs_le.mp (AccuratePair.iff.mp
    (h.2.2.origin (y := 0) (by simp; positivity))).2).2
  simp only [shapeCost,Int.cast_zero,sub_self,zero_div,loss_zero,mul_zero,sub_zero,zero_add] at h₃
  apply (radial_linear ht hy).trans
  apply le_trans _ hr
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ (beta_pos _) (lowerFactor_pos hc)]
  rw [Q0,score0_eq hk] at h₂
  rw [Q0] at h₃
  linarith only [hd,h₂,h₃,score0_le_seed (hξ 0) 0,
    (Nat.cast_le.mpr h₁ : (seed 0 (ξ (0,t)) : ℝ) ≤ k)]

theorem free_step (ht : 0 < t) (hM : maxSpeed ≤ M) (hN : (M+1)*t ≤ N)
    (hc : 0 < c) (hα : α ≤ 1/2) (hE : 0 ≤ E)
    (hgap : GapEstimate M A α (lowerFactor c))
    (hw : 4*A*maxSpeed*angularWidth ((M+1)*t) ≤ angularWidth t)
    (hD : 0 ≤ D) (hd : E + F + G ≤ D * beta t) (hr : 2*(1 + 2*D/lowerFactor c) ≤ R) :
    ∀ᵐ ξ ∂process, Slab t c α E (ξ (0,t)) →
      Slab (M*t) c α F (ξ (t,↑((M+1)*t))) →
      Slab ((M+1)*t) c α G (ξ (0,↑((M+1)*t))) →
      FreeCut ((M+1)*t) N R ξ → FreeCut t N R ξ := by
  let s := (M+1)*t
  have hts : (t : ℝ) ≤ s :=
    NNReal.coe_le_coe.mpr (le_mul_of_one_le_left ht.le (by simp))
  filter_upwards [concat t.coe_nonneg hts,cut_depth 0 t,cut_depth t s,
    cut_depth 0 s,cut_consistent 0 t,cut_consistent t s,
    seed_extend hts (NNReal.coe_le_coe.mpr hN)] with ξ hj h₁ h₂ h₃ h₄ h₅ he h hm hb
  rintro ⟨z,m,hz,hq,hseed⟩
  change passageScore 0 z (ξ (0,s)) = ↑m at hq
  rw [hj] at h₃ hq
  obtain ⟨y,k,l,hk,hl,heq⟩ := passage_split h₁ h₂ h₄ h₅ (h₃ 0) hq
  have hQ : Q0 s 0 z (ξ (0,s)) = Q0 t 0 y (ξ (0,t)) + Q0 (M*t) y z (ξ (t,s)) := by
    rw [Q0,Q0,Q0,hj,score0_eq hq,score0_eq hk,score0_eq hl,heq,Nat.cast_add]
    unfold s
    push_cast
    ring
  have h₆ := h.radius_pair hm hb ht hM hc hα hE hgap hw
    (y := y) (by simp [hk]) hQ hD hd
  refine ⟨y,k,by linarith only [h₆,hz,hr],hk,hseed.trans ?_⟩
  rw [heq,add_assoc]
  exact Nat.add_le_add_left (he y z l hl) k

end Response

end
end KPZ
