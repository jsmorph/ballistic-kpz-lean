module

public import KPZ.Range.Quantize
public import KPZ.Fields.TileProbability

@[expose] public section

namespace KPZ.Range

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals
open Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {s : ℝ≥0} {C p r D A U H G R q v d t : ℝ} {i j o : ℤ} {S : Set ℝ}
  {ω : Slice} {ρ : Timeline} {B : Box} {m k : ℕ} {w : List Move}
variable {L ε δ : ℝ} {ν : Slice} {h : ℝ≥0} {x y x' y' : ℤ}
variable {z : ℤ}

theorem Attained.translate (h : Attained s B x y ω) (z : ℤ) :
    Attained s ((boxes (Equiv.addRight z)).symm B) (x-z) (y-z)
      (relabel (Equiv.addRight z) ω) := by
  obtain ⟨k,hk,he⟩ := h
  refine ⟨k,?_,?_⟩
  · rw [relabel,Equiv.apply_symm_apply]
    simpa [sub_eq_add_neg] using hk.shift (-z)
  · rw [Q0_shift,sub_add_cancel,sub_add_cancel,he]

theorem sub_mem (hx : x ∈ B) (z : ℤ) : x-z ∈ (boxes (Equiv.addRight z)).symm B := by
  simpa [boxes,Finset.mem_map_equiv] using hx

theorem translate_near (hB : ∀ x ∈ B, |(x:ℝ)-z| ≤ L*spatialWidth s) :
    ∀ x ∈ (boxes (Equiv.addRight z)).symm B, Near s L x := by
  intro x hx
  have he : x+z ∈ B := by simpa [boxes,Finset.mem_map_equiv] using hx
  simpa [Near] using hB _ he

theorem Stable.reachable (h : Stable s L A R ε ω) (hs : A*beta s < speed*s)
    (hx : Near s L x) (hy : Near s L y) : passageScore x y ω ≠ ⊥ := by
  intro he
  have hb := (abs_le.mp (h.2.1 x y hx hy)).2
  simp [Q0,score0,he] at hb
  exact hs.not_ge hb

theorem quantize_block (hL : 1 ≤ L) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ s : ℝ≥0 in atTop, ∀ (z : ℤ) (B : Box),
      (∀ x ∈ B, |(x:ℝ)-z| ≤ L*spatialWidth s) →
      ∃ (code : History → Fin N) (G : Set Slice), Measurable code ∧ MeasurableSet G ∧
        (clocks s).real Gᶜ ≤ δ ∧
        ∀ ω ∈ G, ∀ ν ∈ G, code (ω B) = code (ν B) → ∀ x ∈ B, ∀ y ∈ B,
          Attained s B x y ω → passageScore x y ν ≠ ⊥ ∧ Q0 s x y ν-Q0 s x y ω ≤ ε*beta s := by
  obtain ⟨A,R,_,hR,h⟩ := stable hL (half_pos hε) hδ
  refine ⟨Fintype.card (Labels L R A (ε/2) → Bool),Fintype.card_pos,?_⟩
  have ht := beta_div_tendsto.const_mul A
  rw [mul_zero] at ht
  filter_upwards [h,eventually_gt_atTop 0,ht.eventually_lt_const speed_pos] with s h hs ht z B hB
  have hs₀ : A*beta s < speed*s :=
    (div_lt_iff₀ (NNReal.coe_pos.mpr hs)).mp (by rw [mul_div_assoc]; exact ht)
  let e := Equiv.addRight z
  let D := (boxes e).symm B
  let G := {ω | Stable s L A R (ε/2) (relabel e ω)}
  have hl := relabel_clocks e s
  have hG : MeasurableSet G := (measurable_Stable _ _ _ _ _).preimage hl.measurable
  have hp : (clocks s).real Gᶜ ≤ δ := h.pull hl
  refine ⟨fun l => code s D L R A (ε/2) (l.map e.symm),G,.of_discrete,hG,hp,?_⟩
  intro ω hω ν hν he x hx y hy ha
  have h₁ : code s D L R A (ε/2) (relabel e ω D) = code s D L R A (ε/2) (relabel e ν D) := by
    simpa [relabel,D] using he
  have h₂ := one_sided hs (zero_lt_one.trans_le hR) (half_pos hε) (translate_near hB)
    hω hν h₁ (sub_mem hx z) (sub_mem hy z) (ha.translate z)
  constructor
  · have hν' : Stable s L A R (ε/2) (relabel (Equiv.addRight z) ν) := hν
    have h₃ := hν'.reachable hs₀ (translate_near hB _ (sub_mem hx z))
      (translate_near hB _ (sub_mem hy z))
    rwa [score_shift,sub_add_cancel,sub_add_cancel] at h₃
  rwa [Q0_shift,Q0_shift,sub_add_cancel,sub_add_cancel,two_mul,add_halves] at h₂

end
end KPZ.Range
