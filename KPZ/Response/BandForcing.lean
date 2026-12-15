module

public import KPZ.Response.BandCover
public import KPZ.Response.LocalInterior

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

open Calibration

def common (u v : ℝ) (D : Box) (H : ℝ) (y : Input) :=
  ∀ B ⊆ D, ∀ E ⊆ D, y ∉ paired u v B E H H

def result (t : ℝ≥0) (u v : ℝ) (c : ℤ) (S : Set ℝ) (m H L : ℝ) : Set Input :=
  {y | y ∈ high u v (inner t c) H ∧
    Margin S (outer t c) u v (spatialWidth t) L y ∧
    common u v (outer t c) (H-m*beta t) y}

variable {D : Box} {S : Set ℝ} {u v W H L m ξ C : ℝ} {t : ℝ≥0} {c : ℤ}

theorem margin_depends : Depends (rectangle u v D) {y | Margin S D u v W L y} := by
  intro y z h
  simp only [Margin,Set.mem_ofPred_eq]
  refine forall_congr' fun a => forall_congr' fun _ => forall_congr' fun b =>
    forall_congr' fun _ => forall_congr' fun ha => forall_congr' fun _ =>
    forall_congr' fun hb => forall_congr' fun x => forall_congr' fun _ =>
    forall_congr' fun E => forall_congr' fun hE => ?_
  rw [local_read (y := y) (w := z) (s := a) (t := b) (B := E) fun i h₁ h₂ x hx =>
    h (show (i,x) ∈ rectangle u v D from
      ⟨(Int.floor_mono ha).trans h₁,h₂.trans_le (Int.ceil_mono hb),hE hx⟩)]

theorem result_depends (h : u ≤ v) :
    Depends (rectangle u v (outer t c)) (result t u v c S m H L) := by
  intro y z he
  refine and_congr (((high_depends h).mono (rect_mono (inner_subset _ _))) he)
    (and_congr (margin_depends he) ?_)
  exact forall_congr' fun B => forall_congr' fun hB =>
    forall_congr' fun E => forall_congr' fun hE =>
      not_congr (paired_depends h hB hE he)

structure Change (t : ℝ≥0) (u v : ℝ) (c : ℤ) (S : Set ℝ) (m ξ C : ℝ) where
  H : ℝ
  L : ℝ
  threshold : 2*m*beta t ≤ H
  feasible : H ≤ L
  size : L ≤ C*beta t
  add : Addition (rectangle u v (inner t c)) (high u v (inner t c) H)
  density : (law.prod noiseLaw).map add.act ≤ ENNReal.ofReal C • law
  good : Set Input
  measurable : MeasurableSet good
  localGood : Depends (rectangle u v (outer t c)) good
  localTest : Depends (rectangle u v (outer t c)) (add.passes good)
  test : law.real (add.passes good)ᶜ ≤ ξ
  output : good ⊆ result t u v c S m H L

private theorem Prepared.change_of_cover
    {T : Set ℝ} (h : Prepared t u v c (cuts T) m ξ C)
    (hm : 1 ≤ m) (huv : u ≤ v) (ht : T.Countable) (hs : S ⊆ cuts T)
    (hp : ∀ a : ℚ, project u v a ∈ cuts T) :
    Nonempty (Change t u v c S m ξ C) := by
  have h₀ : 0 < m*beta t := mul_pos (zero_lt_one.trans_le hm) (beta_pos _)
  have hH : 0 < h.H-m*beta t := by linarith only [h.threshold,h₀]
  have hL : 0 ≤ h.L := by linarith only [h.feasible,h.threshold,h₀]
  have he : h.good ≤ᵐ[law] result t u v c S m h.H h.L := by
    filter_upwards [regular,mesh_ae ht] with y hy hy' hg
    obtain ⟨hh,hf,hp'⟩ := h.output y hg
    exact ⟨hh,fun a ha b hb => hf a (hs ha) b (hs hb),fun _ hB _ hE hh =>
      hp' (hf.cover_paired hy' hy hL huv hp hB hE hH hh)⟩
  obtain ⟨U,hu,hU,hd,hd',hm'⟩ := h.change.strengthen (rect_mono (inner_subset _ _))
    h.measurable h.test (result_depends huv) he
  exact ⟨h.H,h.L,h.threshold,h.feasible,h.size,h.change,h.density,U,hU,hd,hd',hm',hu⟩

/-- The local change in (enc-force), with a common-ring assertion at
the weak threshold and the displacement estimate on any countable cut set. -/
theorem encounter_change (hm : 1 ≤ m) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∃ b : ℝ, 0 < b ∧ b ≤ t/2 ∧
      ∀ (u : ℝ) (c : ℤ) (S : Set ℝ), S.Countable → Nonempty (Change t u (u+b) c S m ξ C) := by
  obtain ⟨C,hC,h⟩ := prepare hm hξ hξ'
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with t ht
  obtain ⟨b,hb,hb',hh⟩ := ht
  refine ⟨b,hb,hb',?_⟩
  intro u c S hS
  let T := S ∪ Set.range (fun a : ℚ => project u (u+b) a)
  have hT : T.Countable := hS.union (Set.countable_range _)
  obtain ⟨hp⟩ := hh u c _ (cuts_countable hT)
  exact hp.change_of_cover hm (le_add_of_nonneg_right hb.le) hT
    (fun _ hx => subset_cuts _ (Or.inl hx)) (fun a => subset_cuts _ (Or.inr ⟨a,rfl⟩))

end Band

end Coordinates

end Response

end
end KPZ
