module

public import KPZ.Gain.Refresh
public import KPZ.MarkedRows.Selected
public import KPZ.Centered.Failure

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open Response Response.Coordinates
open scoped ENNReal NNReal
noncomputable section

variable {n N M : ℕ} {K : Type} {s : ℝ≥0}

open Barrier Fields Calibration MarkedRows Centered
variable {ω ν : Sample n} {x : ℕ → ℤ} {R : Fin n → ℝ} {i : Fin n} {r : ℝ}

structure RegularSample (ω : Sample n) : Prop where
  coherent : Barrier.Coherent ω
  full : FiniteDepth (slab 0 n ω) 0
  depth : ∀ i z, FiniteDepth (ω i) z

theorem regular_sample (s : ℝ≥0) (n : ℕ) : ∀ᵐ ω ∂grid s n, RegularSample ω := by
  have hd : ∀ᵐ ω ∂grid s n, ∀ i z, FiniteDepth (ω i) z :=
    ae_all_iff.mpr fun i => (grid_eval s i).quasiMeasurePreserving.ae (finite_depth s)
  filter_upwards [Barrier.coherent_ae s n,hd,
    (first_measure s le_rfl).quasiMeasurePreserving.ae (finite_depth (n*s))] with ω hc h h'
  exact ⟨hc,h' 0,h⟩

theorem compare_step (hω : RegularSample ω) (hν : RegularSample ν) (hx : Chosen s ω x R)
    (he : ∀ j, j ≠ i → ν j = ω j)
    (hp : passageScore (x i) (x (i.val+1)) (ν i) ≠ ⊥)
    (hq : Q0 s (x i) (x (i.val+1)) (ν i) - Q0 s (x i) (x (i.val+1)) (ω i) ≤ r*beta s) :
    value s ν - value s ω ≤ r := by
  obtain ⟨p,hp',hs⟩ := hx.optimal
  obtain ⟨B,hB⟩ := hp'.trip
  rw [← hs _ i.isLt.le, ← hs _ i.isLt] at hp hq
  have hu := resampled_track (s:=s) hν.coherent hν.full hB hp'.start hp'.finish rfl i he hp
  have hl := (adjusted_step hB s i (hω.depth _ _)).2
  rw [value,value,← sub_div,div_le_iff₀ (beta_pos _)]
  linarith only [hu,hl,hq,hp'.value]

def vicinity (s : ℝ≥0) (x : ℤ) (R : ℝ) : Box :=
  Finset.Icc (x-⌊R*spatialWidth s⌋) (x+⌊R*spatialWidth s⌋)

theorem mem_vicinity {x z : ℤ} : z ∈ vicinity s x r ↔ |(z:ℝ)-x| ≤ r*spatialWidth s := by
  rw [vicinity,Finset.mem_Icc,← Int.cast_sub,← Int.cast_abs, ← Int.le_floor, abs_le]
  omega

theorem avoid_step (hω : RegularSample ω) (hν : RegularSample ν) (hx : Chosen s ω x R)
    (he : ∀ j, j ≠ i → ν j = ω j)
    (hm : ω i (vicinity s (x i.val) (R i)) = ν i (vicinity s (x i.val) (R i))) :
    value s ν - value s ω ≤ 0 := by
  obtain ⟨k,hk,hq⟩ := hx.leg i (vicinity s (x i.val) (R i)) (fun _ => mem_vicinity.mpr)
  rw [hm] at hk
  obtain ⟨hp,hl⟩ := leg_price (hν.depth _ _) hk s
  exact compare_step hω hν hx he hp (by rw [hq, zero_mul, sub_nonpos]; exact hl)

theorem global_attained {ξ : Slice} {B : Box} {a b z : ℤ}
    (h : Range.Attained s ((boxes (Equiv.addRight z)).symm B) a b
      (relabel (Equiv.addRight z) ξ)) : Range.Attained s B (a+z) (b+z) ξ := by
  obtain ⟨k,hk,hq⟩ := h
  rw [relabel,Equiv.apply_symm_apply] at hk
  rw [Q0_shift] at hq
  refine ⟨k,?_,hq⟩
  have hh := hk.shift z
  simpa [List.map_map,Function.comp_def] using hh

end
end KPZ.Gain
