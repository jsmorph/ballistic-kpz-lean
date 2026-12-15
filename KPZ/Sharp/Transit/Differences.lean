module

public import KPZ.Sharp.Transit.Observed

@[expose] public section

namespace KPZ.Sharp.Transit

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Packing Output

variable {g : Grid} {c : Setup} {s : Bool} {u : Fin g.rows} {i j k : ℤ}
  {v w : Vertex} {ω η : Inputs} {a : Point} {l : Label c.f}
  {F : Inputs → ℝ} {K : ℝ}

theorem small_later (h : Small c.Λ F K) (i : ℤ) :
    Small c.Λ (fun ω => F (later c i ω)) K :=
  ⟨regular_later h.toRegular i,(later_mean c i (continuous_abs.measurable.comp h.meas)).le.trans
    h.bound⟩

theorem gap_total (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (n : ℕ) :
    Small c.Λ (fun ω => gap hg u s ω-gap hg u s (later c n ω)) (n*(2*costBound)) := by
  let L (i : ℕ) (ω : Inputs) := gap hg u s (later c i ω) -
    gap hg u s (later c 1 (later c i ω))
  have ht := Small.sum (Finset.range n) L (fun i _ => small_later (gap_step hg u s) i)
  rw [Finset.card_range] at ht
  apply ht.congr
  intro ω
  have he (i : ℕ) : L i ω = gap hg u s (later c i ω)-gap hg u s (later c (i+1:ℕ) ω) := by
    unfold L
    rw [later_add,Nat.cast_add,Nat.cast_one,add_comm 1]
  simp_rw [he]
  rw [Finset.sum_range_sub' (fun i : ℕ => gap hg u s (later c i ω)),Nat.cast_zero,later_zero]

def mismatch (hg : FrameAt g c) (u : Fin g.rows) (ω : Inputs) :=
  |gap hg u false ω-gap hg u false (later c 20000 ω)| +
  |gap hg u true (later c 64 ω)-gap hg u true (later c 19936 ω)|

def mismatchBound : ℝ := 20000*(2*costBound)+19872*(2*costBound)

theorem mismatch_nonneg (hg : FrameAt g c) (u : Fin g.rows) (ω : Inputs) :
    0 ≤ mismatch hg u ω := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem mismatch_small (hg : FrameAt g c) (u : Fin g.rows) :
    Small c.Λ (mismatch hg u) mismatchBound := by
  have h := (gap_total hg u false 20000).abs.add
    ((small_later (gap_total hg u true 19872) 64).abs)
  simp only [Nat.cast_ofNat] at h
  apply h.congr
  intro ω
  simp only [Pi.add_apply,later_add,show (19872:ℤ)+64 = 19936 by rfl]
  rfl

theorem slot_or_end {α : Type*} {F : Inputs → α} (h : Uses (box c.f 0 407) F)
    (hi : |i| ≤ 100 ∨ |i-20000| ≤ 100) :
    Uses (Choice.ends c) (fun ω => F (later c i ω)) := by
  rcases hi with hl|hr
  · apply (slot_near h (S := 100) hl).mono
    exact fun _ hp => .inl (box_mono c.drift.le (by decide) hp)
  apply (slot_uses h i).mono
  intro p hp
  right
  have hb : slot c i ∈ box c.f (slot c Output.width) 100 := by
    rw [slot,slot,c.base_near,distance_bounds]
    simp only [tile,add_zero,sub_zero,Output.width,Nat.cast_ofNat]
    exact ⟨hr,hr⟩
  exact box_mono c.drift.le (by decide) (box_add hb hp)

theorem first_end {α : Type*} {F : Inputs → α} (h : Uses (box c.f 0 407) F) :
    Uses (Choice.ends c) F :=
  h.mono (fun _ hp => .inl (box_mono c.drift.le (by decide) hp))

theorem mismatch_uses (hg : FrameAt g c) (u : Fin g.rows) :
    Uses (Choice.ends c) (mismatch hg u) := by
  intro ω η he
  have h₀ := first_end (gap_uses hg u false) ω η he
  have h₁ := slot_or_end (gap_uses hg u false) (i := 20000) (by decide) ω η he
  have h₂ := slot_or_end (gap_uses hg u true) (i := 64) (by decide) ω η he
  have h₃ := slot_or_end (gap_uses hg u true) (i := 19936) (by decide) ω η he
  dsimp only at h₁ h₂ h₃
  rw [mismatch,mismatch,h₀,h₁,h₂,h₃]

end
end KPZ.Sharp.Transit
