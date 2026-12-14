module

public import KPZ.Tests.Padding
public import KPZ.MeshSpeed

@[expose] public section

namespace KPZ.Tests

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

def span (c : Setup) (t : ℕ) := t*c.f.layers+2*padding c

def budgetTilt (c : Setup) (t : ℕ) (p : ℝ) (ω : Inputs) :=
  Penalty.tilt c.Λ (Penalty.window ω.1 (-(padding c:ℤ)) (span c t)) 0 p

def meanTilt (Λ n : ℕ) (p : ℝ) := ∫ z, Penalty.tilt Λ z 0 p ∂law Λ n

variable {c : Setup} {P t r : ℕ} {j : ℤ} {u : ℝ} {ω : Inputs} {A : Set Vertex}

theorem Travel.padded {q : ℝ} (h : Travel c P ω 0 (finish t j) q A) :
    ∃ v p, Walk c.Λ ω.1 (.site (-(padding c:ℤ)) 0)
      (.site (-(padding c:ℤ)+(span c t:ℕ)) (j*c.f.drift)) v p ∧
      Penalty.v c.Λ * ((span c t:ℝ)*(tau c.Λ:ℝ)) - v ≤ c.β*q+padBound c := by
  obtain ⟨v,p,hv,hq⟩ := h.pad
  have hx : stop c (finish t j) =
      .site (-(padding c:ℤ)+(span c t:ℕ)) (j*c.f.drift) := by
    simp only [stop,Setup.base,finish,span,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    rw [Vertex.site.injEq]
    exact ⟨by ring,rfl⟩
  have hy : start c 0 = .site (-(padding c:ℤ)) 0 := by simp [start]
  rw [hx,hy] at hv hq
  refine ⟨v,p,hv,?_⟩
  simp only [charge,duration,Vertex.height,Int.cast_mul,Int.cast_add,Int.cast_ofNat,
    Int.cast_neg,Int.cast_natCast] at hq
  linarith only [hq]

theorem Travel.bound (h : Travel c P ω 0 (finish t j) u A) :
    (j*c.f.drift).natAbs ≤ span c t := by
  obtain ⟨v,p,hv,_⟩ := h.padded
  have ht := hv.displacement
  simp only [Vertex.height,Vertex.position,abs_le] at ht
  omega

theorem Travel.tilt (h : Travel c P ω 0 (finish t j) u A) (p : ℝ) :
    p*c.f.drift*j + v c.Λ*((span c t:ℝ)*(tau c.Λ:ℝ)) ≤
      budgetTilt c t p ω + c.β*u + padBound c := by
  obtain ⟨q,w,hw,hq⟩ := h.padded
  have hd : ((j*c.f.drift)-0).natAbs ≤ span c t := by simpa using h.bound
  have hx := (add_le_add_left hw.le_gain
    (p*(((j*c.f.drift:ℤ):ℝ)-(0:ℤ)))).trans (gain_le_tilt _ _ p hd)
  simp only [Int.cast_mul,Int.cast_zero,sub_zero] at hx
  unfold budgetTilt
  linarith only [hx,hq]

theorem budget_law (c : Setup) (t : ℕ) :
    MeasurePreserving (fun ω => Penalty.window ω.1 (-(padding c:ℤ)) (span c t))
      (inputs c.Λ) (law c.Λ (span c t)) :=
  (world_window _ _ _).comp (bits_law _)

theorem budget_integrable (c : Setup) (t : ℕ) (p : ℝ) :
    Integrable (budgetTilt c t p) (inputs c.Λ) :=
  (budget_law c t).integrable_comp_of_integrable (tilt_integrable _ _ _ _)

theorem budget_mean (c : Setup) (t : ℕ) (p : ℝ) :
    ∫ ω, budgetTilt c t p ω ∂inputs c.Λ = meanTilt c.Λ (span c t) p := by
  have h := budget_law c t
  have hx := integral_map (μ := inputs c.Λ) h.measurable.aemeasurable
    (measurable_tilt c.Λ (span c t) 0 p).aestronglyMeasurable
  rw [h.map_eq] at hx
  exact hx.symm

theorem Strategy.finite_bound (a : Strategy c P t r) (p : ℝ) :
    p*c.f.drift*a.meanJ+v c.Λ*((span c t:ℝ)*(tau c.Λ:ℝ)) ≤
      meanTilt c.Λ (span c t) p + c.β*(a.meanQ+a.meanE)+padBound c := by
  have h₁ := a.ij.const_mul (p*c.f.drift)
  have h₀ : Integrable (fun ω => a.q ω+a.e ω) (inputs c.Λ) := a.iq.add a.ie
  have h₂ : Integrable (fun ω => budgetTilt c t p ω+c.β*(a.q ω+a.e ω)) (inputs c.Λ) :=
    (budget_integrable c t p).add (h₀.const_mul c.β)
  have h := integral_mono (h₁.add (integrable_const _)) (h₂.add (integrable_const _))
    (fun ω => (a.path ω).tilt p)
  simp only [Pi.add_apply,integral_add h₁ (integrable_const _),
    integral_add h₂ (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_add (budget_integrable _ _ _) (h₀.const_mul c.β),
    integral_add a.iq a.ie,budget_mean] at h
  exact h

theorem meanTilt_limit {Λ : ℕ} (hΛ : 0 < Λ) (p : ℝ) :
    Tendsto (fun n : ℕ => meanTilt Λ n p / (n*(tau Λ:ℝ))) atTop (𝓝 (V Λ p)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (mesh_speed hΛ p)
    (fun _ => norm_nonneg _) (fun n => ?_)
  rw [Real.norm_eq_abs,meanTilt,← integral_div]
  have hi := (tilt_integrable Λ 0 p (law Λ n)).div_const ((n:ℝ)*(tau Λ:ℝ))
  have ha := abs_integral_le_integral_abs (μ := law Λ n)
    (f := fun z => Penalty.tilt Λ z 0 p/(n*(tau Λ:ℝ))-V Λ p)
  simpa only [integral_sub hi (integrable_const _),integral_const,probReal_univ,
    one_smul] using ha

end
end KPZ.Tests
