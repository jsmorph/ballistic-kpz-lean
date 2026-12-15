module

public import KPZ.Narrow.Failures

@[expose] public section

namespace KPZ.Narrow

open MeasureTheory Set Filter Penalty Road Local Junction KPZ.Lattice
open scoped Classical
noncomputable section

variable {x y z : Point} {f : Point → ℝ} {w : List Point}
  {c : Setup} {J P T : ℕ} {ω : Inputs} {K A : ℝ}

namespace Grid

variable (g : Grid)

open Activation Trials Tests Topology

variable {p ε : ℝ} {F : Filter ℕ} {C : ℕ → Setup}

def Sparse (c : Setup) (P T : ℕ) (A : ℝ) :=
  ∀ L : ℕ, let f := fun ω => bestList 0 L 1 (fun z => ind (g.failure c P T A z) ω)
    Integrable f (inputs c.Λ) ∧ g.b * (∫ ω, f ω ∂inputs c.Λ) ≤ (g.a:ℝ)*(L+1)

theorem sparse (c : Setup) (ha : savingRadius P T ≤ g.a)
    (hp : ∀ z, (inputs c.Λ).real (g.failure c P T A z) ≤ p)
    (he : (span g.m:ℝ)*(48*(g.reach+1:ℝ)^2*Real.sqrt p) ≤ 1) : g.Sparse c P T A := by
  let F (z : Point) (ω : Inputs) := ω ∈ g.failure c P T A z
  let Z (z : Point) (ω : Inputs) := Panels.bit (F z ω)
  have hm (z) : MeasurableSet {ω | F z ω} := (g.failure_event c ha A z).meas
  have hb : g.a ≤ g.b := by have := g.aspect; omega
  have hr : RangeBound (inputs c.Λ) Z g.reach := Panels.bit_range hm
    (fun z => (g.failure_event c ha A z).uses)
    (fun _ _ => Access.separated c g.a_pos hb) c.Λ
  have hh : 0 ≤ p := measureReal_nonneg.trans (hp 0)
  have ht (z : Point) (u : ℝ) (_ : 0 < u) :
      (inputs c.Λ).real (above Z u z) ≤ p/(max 1 u)^(2*(1+1:ℕ)) := by
    rcases le_total 1 u with hu|hu
    · have he : above Z u z = ∅ := eq_empty_of_forall_notMem fun ω h =>
        (not_lt_of_ge ((Panels.bit_le (F z ω)).trans hu)) h
      rw [he,measureReal_empty]
      positivity
    rw [max_eq_left hu,one_pow,div_one]
    apply le_trans _ (hp z)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω h
    change u < Panels.bit (F z ω) at h
    by_contra hn
    rw [Panels.bit,ite_eq_right (show ¬ F z ω from hn)] at h
    linarith
  intro L
  obtain ⟨hi,h⟩ := hr.sparse_capped_tail (fun z => Panels.bit_measurable (hm z))
    (fun _ _ => Panels.bit_nonneg _) hh zero_lt_one Nat.one_pos ht 0 L 1
  refine ⟨hi,?_⟩
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
  rw [b,Nat.cast_mul]
  exact le_trans (le_of_eq (by push_cast; ring))
    (show (span g.m:ℝ)*(48*(g.reach+1:ℝ)^2*Real.sqrt p)*(g.a*(L+1:ℝ)) ≤ _ from
      mul_le_of_le_one_left (by positivity) he)

theorem reaches_cross (ha : 15503 ≤ g.run)
    (h : Realize.Reaches c P g.run 0 0 (1/span g.m) ⌊0*(g.run:ℝ)⌋ ω) :
    ω ∈ g.cross c P := by
  have hs : (1:ℝ) ≤ span g.m := by exact_mod_cast (show 1 ≤ span g.m by
    have := g.span_large; omega)
  have hx : 0 < 1/(span g.m:ℝ) := by positivity
  have hu := div_le_self zero_le_one hs
  obtain ⟨q,hf,hq⟩ := h.in_box (R := 4) ha (by rw [abs_zero]; push_cast; linarith) hx
  simp only [zero_mul,Int.floor_zero,zero_add] at hf hq
  obtain ⟨_,w,hw,hv⟩ := hf
  refine ⟨q,w,hw,hq.trans ?_,hv⟩
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast (show g.run ≤ span g.m*g.a from Nat.sub_le _ _)

theorem zero_interior (F : Filter ℕ) (C : ℕ → Setup) (hs : Spacing J P) :
    Realize.Interior F C P 0 := by
  have h : (400000:ℝ) ≤ J := by exact_mod_cast hs.large
  exact ⟨_,Hull.road_nonneg F C hs (ν := 1/2) (u := 1/2) (by linarith)
    (by norm_num) le_rfl,by norm_num⟩


theorem prepare [F.NeBot] (hs : Spacing J P) (ht : 0 < T)
    (h₀ : (0,0) ∈ Hull.attainable F C P) {m ρ : ℕ} (hm : 0 < m) (hρ : 0 < ρ) :
    ∃ g : Grid, g.m = m ∧ g.ρ = ρ ∧ J ≤ g.a ∧ T ≤ g.a ∧
      ∀ᶠ A : ℝ in atTop, ∀ᶠ n in F, g.Sparse (C n) P T A := by
  let D := 2*Access.padding 10 (span m)
  let H := (span m:ℝ)*(48*(D+1:ℝ)^2)
  let p := (1/H)^2
  have hd : 0 < span m := by unfold span; positivity
  have hh : 0 < H := by unfold H; positivity
  have hp : 0 < p := by unfold p; positivity
  have h₁ := Realize.realize_floor hs h₀ (zero_interior F C hs)
    (show 0 < 1/(span m:ℝ) by positivity) (half_pos hp)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h₁
  let r := N+J+savingRadius P T+15503
  let g : Grid := ⟨ρ,m,r,hρ,hm,by unfold r; omega⟩
  have ha : N+J+savingRadius P T+15503 ≤ g.a := Nat.le_mul_of_pos_left r hρ
  have ht' : T ≤ g.a := by unfold savingRadius at ha; omega
  have hr := g.run_bounds
  have he : (span g.m:ℝ)*(48*(g.reach+1:ℝ)^2*Real.sqrt p) ≤ 1 := by
    rw [← mul_assoc,show Real.sqrt p = 1/H from Real.sqrt_sq (by positivity)]
    exact (mul_one_div_cancel hh.ne').le
  refine ⟨g,rfl,rfl,by omega,ht',?_⟩
  let B := (((2*g.b+1)^2:ℕ):ℝ)*savingBound J P T
  have hB : Tendsto (fun A : ℝ => B/A^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (n := 2) (by norm_num))
  filter_upwards [eventually_gt_atTop 0,hB.eventually (gt_mem_nhds (half_pos hp))] with A hA hA'
  filter_upwards [hN g.run (by omega)] with n hn
  refine g.sparse (C n) (by omega) (fun z => ?_) he
  apply (measureReal_union_le _ _).trans
  rw [g.gap_prob]
  have hu : (inputs (C n).Λ).real (g.cross (C n) P)ᶜ ≤ p/2 := by
    apply le_trans _ hn
    refine measureReal_mono ?_ (measure_ne_top _ _)
    exact fun _ h => mt (g.reaches_cross (by omega)) h
  exact (add_le_add hu ((g.large_prob (C n) hs ht hA z).trans hA'.le)).trans_eq (add_halves p)

end Grid

end
end KPZ.Narrow
