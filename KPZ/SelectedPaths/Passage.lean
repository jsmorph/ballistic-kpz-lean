module

public import KPZ.SelectedPaths.Frames
public import KPZ.SelectedPaths.Residual
public import KPZ.Lower.Speed

@[expose] public section

namespace KPZ.SelectedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω : Inputs} {u M a ε δ H p K : ℝ}
  {U : Ultrafilter ℕ} {C : ℕ → Setup}

variable {b d h r : ℝ} {z y : Point}

theorem Reached.track (ht : 32000 ≤ T) (hs : Reached c P T a δ u b ω) :
    Track c ω (box c (32*T)) ((T:ℝ)/2) u b (δ*T)
      (c.β*(costBound a δ T + c.residual P (start T u b) ω - c.residual P (finishAt T u b) ω))
      (c.node P (start T u b) ω) (c.node P (finishAt T u b) ω) := by
  obtain ⟨q,w,⟨r,hr,rfl⟩,hq,hs⟩ := hs
  refine ⟨⟨r,w,hr,hs,?_⟩,by simpa only [neg_div] using (start_time c P T u b ω ht).2,
    (finish_time c P T u b ω ht).1⟩
  rw [c.cost_defect (ω := ω)] at hq
  rw [← div_le_iff₀' c.positive]
  unfold Setup.residual
  exact (show defect c.Λ (c.junction P (start T u b) ω).point
    (c.junction P (finishAt T u b) ω).point r ω.1 / c.β ≤ _ from by linarith only [hq])

theorem around (c : Setup) (ht : 1 ≤ T) : box c (32*T) ⊆ c.around 0 (33*T) := by
  intro v hv
  have hs : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  obtain ⟨ht₁,hx₁⟩ := hv
  have ht₂ : |(c.row v:ℝ)| ≤ 33*T := by
    rw [abs_le]
    constructor <;> linarith only [hs,abs_le.mp ht₁,time_bounds c v]
  have hx₂ : |(c.column v:ℝ)| ≤ 33*T := by
    rw [abs_le]
    constructor <;> linarith only [hs,abs_le.mp hx₁,space_bounds c v]
  apply distance_bounds.mpr
  simp only [Setup.tile,Prod.fst_zero,Prod.snd_zero,sub_zero]
  exact_mod_cast And.intro ht₂ hx₂

def Failed (c : Setup) (P T : ℕ) (h M : ℝ) (ω : Inputs) :=
  Lower.fails c P h (h*M) (T:ℝ) (box c (32*T)) ω

theorem price_lower (hh : 0 ≤ h) (hm : 0 ≤ M) (hm' : M ≤ 2) (ht : 6*h ≤ T)
    (hp : ¬ Failed c P T h M ω)
    (ht' : Trip c ω (box c (32*T)) (c.node P z ω) (c.node P y ω) d)
    (he : 2*(δ*T) ≤ offset c M (c.node P y ω)-offset c M (c.node P z ω)) :
    (2*h*δ-2)*T ≤ d/c.β + c.residual P y ω - c.residual P z ω := by
  obtain ⟨r,w,hw,hv,hd⟩ := ht'
  let x := c.junction P z ω
  let x' := c.junction P y ω
  have hh₀ : c.Follows ω x x' (c.cost x x' r) w := ⟨r,hw,rfl⟩
  have h₀ := Lower.pass (x := z) (y := y) (Or.inl rfl) (Or.inl rfl) hh₀ hv (not_or.mp hp).1
  have h₁ := linear_error c x.point h (h*M)
  have h₂ := linear_error c x'.point h (h*M)
  have hb (v : Vertex) : linear h (h*M) c v = h*offset c M v := by unfold linear offset; ring
  rw [hb,abs_of_nonneg hh,abs_of_nonneg (mul_nonneg hh hm)] at h₁ h₂
  rw [c.cost_defect (ω := ω)] at h₀
  change 2*(δ*T) ≤ offset c M x'.point-offset c M x.point at he
  change defect _ x.point x'.point _ _ ≤ d at hd
  change _ ≤ d/c.β + c.balance x' ω - c.balance x ω
  linarith only [h₀,(abs_le.mp h₁).1,(abs_le.mp h₂).2,ht,mul_le_mul_of_nonneg_left he hh,
    mul_le_mul_of_nonneg_left hm' hh,div_le_div_of_nonneg_right hd c.positive.le]

theorem splice_bound {i j x y : ℤ} (ht : 32000 ≤ T) (ht' : 6*h ≤ T)
    (hu : 0 ≤ u) (hm : u ≤ M) (hm' : M ≤ 2) (hδ : 0 < δ) (hg : M-u ≤ δ/4)
    (hh : 0 ≤ h) (hprice : H+4*(a+δ/8)+K < 2*h*δ-2)
    (hw : Positive c ω)
    (hf : Trip c ω (box c ((T:ℝ)/2)) (.site i x) (.site j y) (c.β*(H*T)))
    (hx : r ≤ offset c u (.site i x)) (hx' : offset c u (.site i x) ≤ r+δ*T)
    (hy : 12*(δ*T) ≤ offset c u (.site j y)-offset c u (.site i x))
    (hl : Reached c P T a δ u (r+3*(δ*T)) ω) (hr : Reached c P T a δ u (r+8*(δ*T)) ω)
    (hb : c.residual P (start T u (r+8*(δ*T))) ω -
          c.residual P (finishAt T u (r+3*(δ*T))) ω ≤ K*T) :
    Failed c P T h M ω := by
  by_contra hp
  have ht₁ : 0 < T := by omega
  have hs : box c ((T:ℝ)/2) ⊆ box c (32*T) := by
    have he : (T:ℝ)/2 ≤ 32*T := by linarith [(Nat.cast_pos (α := ℝ)).mpr ht₁]
    exact fun _ hv => ⟨hv.1.trans he,hv.2.trans he⟩
  have h₁ := hl.track ht
  have h₂ := hr.track ht
  have h₃ := splice hw (by positivity) hs hf hx hx' hy h₁ h₂
  have he : 2*(δ*T) ≤ offset c M (c.node P (finishAt T u (r+8*(δ*T))) ω) -
      offset c M (c.node P (start T u (r+3*(δ*T))) ω) := by
    have h₄ := (abs_le.mp (Set.mem_ofPred.mp h₁.1.ends.1.2)).2
    have h₅ := (abs_le.mp (Set.mem_ofPred.mp h₂.1.ends.2.1.2)).1
    have h₆ := (finish_time c P T u (r+8*(δ*T)) ω ht).2
    have h₇ := (start_time c P T u (r+3*(δ*T)) ω ht).1
    unfold offset at h₄ h₅ ⊢
    linarith only [h₄,h₅,mul_le_mul_of_nonneg_left h₆ (sub_nonneg.mpr hm),
      mul_le_mul_of_nonneg_left h₇ (sub_nonneg.mpr hm),
      mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg T)]
  have hi := price_lower hh (hu.trans hm) hm' ht' hp h₃ he
  simp only [add_div,mul_div_cancel_left₀ _ c.positive.ne',costBound,Nat.cast_mul,
    Nat.cast_ofNat] at hi
  linarith only [hi,hb,mul_lt_mul_of_pos_right hprice ((Nat.cast_pos (α := ℝ)).mpr ht₁)]

end
end KPZ.SelectedPaths
