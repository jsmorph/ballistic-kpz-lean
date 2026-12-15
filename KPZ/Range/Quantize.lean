module

public import KPZ.Range.Bins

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

def Attained (s : ℝ≥0) (B : Box) (x y : ℤ) (ω : Slice) :=
  ∃ k, Leg (ω B) x y k ∧ Q0 s x y ω = speed*s-k

def code (s : ℝ≥0) (B : Box) (L R A ε : ℝ) (l : History) :
    Fin (Fintype.card (Labels L R A ε → Bool)) :=
  Fintype.equivFin _ (record s B L R A ε l)

theorem one_sided (hs : 0 < s) (hR : 0 < R) (hε : 0 < ε) (hB : ∀ x ∈ B, Near s L x)
    (hω : Stable s L A R ε ω) (hν : Stable s L A R ε ν)
    (he : code s B L R A ε (ω B) = code s B L R A ε (ν B))
    (hx : x ∈ B) (hy : y ∈ B) (ha : Attained s B x y ω) :
    Q0 s x y ν - Q0 s x y ω ≤ 2*ε*beta s := by
  obtain ⟨k,hk,hq⟩ := ha
  have h₁ := hω.2.1 x y (hB x hx) (hB y hy)
  rw [hq] at h₁
  let b : Labels L R A ε := (⟨_,site_small hs hR (hB x hx)⟩,⟨_,site_small hs hR (hB y hy)⟩,
    ⟨_,level_small hε h₁⟩)
  have h₂ : record s B L R A ε (ω B) b = true :=
    recorded.mpr ⟨x,hx,y,hy,k,hk,rfl,rfl,rfl⟩
  have h₃ : record s B L R A ε (ω B) = record s B L R A ε (ν B) :=
    (Fintype.equivFin _).injective he
  rw [h₃] at h₂
  obtain ⟨x',hx',y',hy',l,hl,h₄,h₅,h₆⟩ := recorded.mp h₂
  have h₇ := level_bound hε h₁ h₆
  have h₈ := hν.2.2 x y x' y' (hB x hx) (hB y hy) (hB x' hx') (hB y' hy')
    (site_bound hs hR (hB x hx) (hB x' hx') h₄) (site_bound hs hR (hB y hy) (hB y' hy') h₅)
  have h₉ : Q0 s x' y' ν ≤ speed*s-l := by
    obtain ⟨m,hm,hm'⟩ := score_above ((Reversal.score_threshold (hν.1 x')).mpr ⟨B,hl⟩)
    rw [Q0,score0_eq hm]
    exact sub_le_sub_left (Nat.cast_le.mpr hm') _
  linarith only [hq,h₇,(abs_le.mp h₈).1,h₉]

theorem quantize (hL : 1 ≤ L) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ s : ℝ≥0 in atTop, ∀ B : Box,
      (∀ x ∈ B, |(x:ℝ)| ≤ L*spatialWidth s) →
      ∃ (code : History → Fin N) (G : Set Slice), MeasurableSet G ∧ 1-δ ≤ (clocks s).real G ∧
        ∀ ω ∈ G, ∀ ν ∈ G, code (ω B) = code (ν B) → ∀ x ∈ B, ∀ y ∈ B,
          Attained s B x y ω → Attained s B x y ν →
          |Q0 s x y ω-Q0 s x y ν| ≤ ε*beta s := by
  obtain ⟨A,R,_,hR,h⟩ := stable hL (half_pos hε) hδ
  refine ⟨Fintype.card (Labels L R A (ε/2) → Bool),Fintype.card_pos,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with s h hs B hB
  let G := {ω | Stable s L A R (ε/2) ω}
  have hG : MeasurableSet G := measurable_Stable _ _ _ _ _
  have hp : (clocks s).real Gᶜ ≤ δ := h
  rw [probReal_compl_eq_one_sub hG] at hp
  refine ⟨code s B L R A (ε/2),G,hG,by linarith only [hp],?_⟩
  intro ω hω ν hν he x hx y hy h₁ h₂
  have hR' := zero_lt_one.trans_le hR
  have h₃ := one_sided hs hR' (half_pos hε) hB hω hν he hx hy h₁
  have h₄ := one_sided hs hR' (half_pos hε) hB hν hω he.symm hx hy h₂
  rw [two_mul,add_halves] at h₃ h₄
  exact abs_sub_le_iff.mpr ⟨h₄,h₃⟩

end
end KPZ.Range
