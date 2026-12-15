module

public import KPZ.Geodesics.Planar

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

open Real Intrinsic Intervals Calibration Fields
open Comparison Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {W A : ℕ → ℝ} {k l : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T J : ℝ≥0}
  {i j m o : ℤ} {n : ℕ} {ρ : Timeline}
  {K : ℕ} {w α : ℝ}
  {ι : Type*} {l₀ : Filter ι} {X : ι → Model K B R C p r L}
  {a₀ d₀ u₀ v₀ w₀ : ℤ} {Z : ℤ → ℤ}

structure Optimizer (ρ : Timeline) (a d i o : ℤ) (Z : ℤ → ℤ) : Prop where
  start : Z a = i
  finish : Z d = o
  link : ∀ {u v : ℤ}, a ≤ u → u ≤ v → v ≤ d → Route u v (Z u) (Z v) ρ
  add : ∀ {u v : ℤ}, a ≤ u → u ≤ v → v ≤ d →
    passage a v i (Z v) ρ = passage a u i (Z u) ρ + passage u v (Z u) (Z v) ρ

theorem Optimizer.chain (h : Optimizer ρ a₀ d₀ i o Z) (ha : a₀ ≤ u₀)
    (hu : u₀ ≤ v₀) (hv : v₀ ≤ w₀) (hd : w₀ ≤ d₀) :
    passage u₀ w₀ (Z u₀) (Z w₀) ρ =
      passage u₀ v₀ (Z u₀) (Z v₀) ρ + passage v₀ w₀ (Z v₀) (Z w₀) ρ := by
  linarith only [h.add ha hu (hv.trans hd),h.add (ha.trans hu) hv hd,h.add ha (hu.trans hv) hd]

theorem Optimizer.to_end (h : Optimizer ρ a₀ d₀ i o Z) (ha : a₀ ≤ u₀) (hd : u₀ ≤ d₀) :
    passage a₀ d₀ i o ρ = passage a₀ u₀ i (Z u₀) ρ + passage u₀ d₀ (Z u₀) o ρ := by
  simpa only [h.finish] using h.add ha hd le_rfl

theorem Optimizer.portion (h : Optimizer ρ a₀ d₀ i o Z) (ha : a₀ ≤ u₀)
    (hu : u₀ < v₀) (hd : v₀ ≤ d₀) :
    Portion gridTimes a₀ d₀ u₀ v₀ i o (Z u₀) (Z v₀) 0 ρ := by
  refine ⟨mem_grid _,mem_grid _,Int.cast_lt.mpr hu,?_,(h.link ha hu.le hd).path,?_,?_⟩
  · simpa only [h.start] using h.link le_rfl ha (hu.le.trans hd)
  · simpa only [h.finish] using h.link (ha.trans hu.le) hd le_rfl
  rw [← h.add ha hu.le hd,← h.to_end (ha.trans hu.le) hd,add_zero]

theorem Optimizer.near (h : Optimizer ρ a₀ d₀ i o Z)
    (hp : Problem gridTimes N D a₀ d₀ i o ρ) (hl : Localized gridTimes N D R ρ)
    (ha : a₀ ≤ u₀) (hd : u₀ ≤ d₀) : Motion.Near N R (Z u₀) := by
  apply (hl hp).2.2 u₀ (mem_grid _) (Z u₀)
  · simpa only [h.start] using h.link le_rfl ha hd
  · simpa only [h.finish] using h.link ha hd le_rfl
  rw [← h.to_end ha hd]
  exact le_add_of_nonneg_right (mul_nonneg zero_le_two (beta_pos _).le)

theorem Optimizer.single (hc : Coherent gridTimes ρ) (a i : ℤ) :
    Optimizer ρ a a i i (fun _ => i) := by
  have hh := Route.wait hc (mem_grid a) (mem_grid a) le_rfl i
  refine ⟨rfl,rfl,?_,?_⟩
  · intro u v ha hu hd
    have : u = a := by omega
    have : v = a := by omega
    subst u v
    exact hh
  intro u v ha hu hd
  have : u = a := by omega
  have : v = a := by omega
  subst u v
  rw [(hh.at_equal rfl).2,add_zero]

theorem Optimizer.extend (h : Optimizer ρ a₀ d₀ i j Z)
    (hc : Coherent gridTimes ρ) (had : a₀ ≤ d₀)
    (hl : Route d₀ (d₀+1:ℤ) j o ρ)
    (hv : passage a₀ (d₀+1:ℤ) i o ρ = passage a₀ d₀ i j ρ + passage d₀ (d₀+1:ℤ) j o ρ) :
    ∃ Y, Optimizer ρ a₀ (d₀+1) i o Y := by
  let Y (v : ℤ) := if v ≤ d₀ then Z v else o
  have hy {v : ℤ} (hv : v ≤ d₀) : Y v = Z v := ite_eq_left hv
  have hy' : Y (d₀+1) = o := ite_eq_right (by omega)
  have link {u v : ℤ} (ha : a₀ ≤ u) (hu : u ≤ v) (hd : v ≤ d₀+1) :
      Route u v (Y u) (Y v) ρ := by
    by_cases h₀ : v ≤ d₀
    · rw [hy h₀,hy (hu.trans h₀)]
      exact h.link ha hu h₀
    have he : v = d₀+1 := by omega
    subst v
    rw [hy']
    rcases hu.eq_or_lt with rfl|hu
    · rw [hy']
      exact Route.wait hc (mem_grid _) (mem_grid _) le_rfl _
    have h₁ : u ≤ d₀ := by omega
    rw [hy h₁]
    have h₂ := h.link ha h₁ le_rfl
    rw [h.finish] at h₂
    exact (h₂.append hl hc (mem_grid _) (mem_grid _) (mem_grid _)).1
  refine ⟨Y,(hy had).trans h.start,hy',link,?_⟩
  intro u v ha hu hd
  by_cases h₀ : v ≤ d₀
  · rw [hy h₀,hy (hu.trans h₀)]
    exact h.add ha hu h₀
  have he : v = d₀+1 := by omega
  subst v
  rcases hu.eq_or_lt with hu|hu
  · subst u
    rw [((link ha le_rfl le_rfl).at_equal rfl).2,add_zero]
  have h₁ : u ≤ d₀ := by omega
  have h₂ := h.link ha h₁ le_rfl
  rw [h.finish] at h₂
  have h₃ := (h₂.append hl hc (mem_grid _) (mem_grid _) (mem_grid _)).2
  have h₄ := h.link le_rfl ha h₁
  rw [h.start] at h₄
  have h₅ := link ha hu.le le_rfl
  rw [hy h₁,hy'] at h₅ ⊢
  have h₆ := (h₄.append h₅ hc (mem_grid _) (mem_grid _) (mem_grid _)).2
  exact le_antisymm h₆ (by linarith only [hv,h₃,h.to_end ha h₁])

theorem optimizer (hc : Coherent gridTimes ρ) (h : Route a₀ d₀ i o ρ) :
    ∃ Z, Optimizer ρ a₀ d₀ i o Z := by
  have ha := Int.cast_le.mp h.time
  generalize he : (d₀-a₀).toNat = m
  induction m generalizing d₀ o with
  | zero =>
    have h₁ : d₀ = a₀ := by omega
    subst d₀
    obtain ⟨rfl,_⟩ := h.at_equal rfl
    exact ⟨_,.single hc _ _⟩
  | succ m ih =>
    obtain ⟨v,rfl⟩ : ∃ v : ℤ, d₀ = v+1 := ⟨d₀-1,by omega⟩
    have hv : a₀ ≤ v := by omega
    obtain ⟨j,h₁,h₂,h₃⟩ := h.split hc (mem_grid _) (mem_grid v) (mem_grid _)
      (Int.cast_le.mpr hv) (Int.cast_le.mpr (by omega))
    obtain ⟨Z,hZ⟩ := ih h₁ hv (by omega)
    exact hZ.extend hc hv h₂ h₃

end
end KPZ.Geodesics
