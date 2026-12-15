module

public import KPZ.Response.BandRate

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

def upper (S : Set ℝ) (D : Box) (u : ℝ) (s : ℝ≥0) (B q : ℝ) (k : ℕ) : Set Input :=
  {y | ∀ a ∈ S, ∀ b ∈ S, u ≤ a → a ≤ b → b ≤ row u s k →
    ∀ x ∈ D, ∀ E ⊆ D, ∀ w, Path (read y a b E) x w →
      earned a b w / beta s ≤ B*k - q*travel w / spatialWidth s}

variable {S : Set ℝ} {D : Box} {u B q F : ℝ} {s : ℝ≥0} {k R : ℕ}

theorem upper_depends :
    Depends (rectangle u (row u s k) D) (upper S D u s B q k) := by
  intro y z h
  simp only [upper,Set.mem_ofPred_eq]
  refine forall_congr' fun a => forall_congr' fun _ => forall_congr' fun b =>
    forall_congr' fun _ => forall_congr' fun ha => forall_congr' fun _ =>
    forall_congr' fun hb => forall_congr' fun x => forall_congr' fun _ =>
    forall_congr' fun E => forall_congr' fun hE => ?_
  rw [local_read (y := y) (w := z) (s := a) (t := b) (B := E) fun m h₁ h₂ x hx =>
    h (show (m,x) ∈ rectangle u (row u s k) D from
      ⟨(Int.floor_mono ha).trans h₁,h₂.trans_le (Int.ceil_mono hb),hE hx⟩)]

theorem upper_of_value (hF : 0 < F) (hk : 1 ≤ k)
    {a b : ℝ} {w : List Move}
    (he : value (F*beta s) (R*spatialWidth s) a b w ≤ 3*k+1) :
    earned a b w / beta s ≤ 16*F*k - (F/R)*travel w/spatialWidth s := by
  have hβ := beta_pos s
  rw [value,div_le_iff₀ (by positivity : 0 < 4*(F*beta s))] at he
  rw [le_sub_iff_add_le,← mul_le_mul_iff_left₀ hβ,add_mul,div_mul_cancel₀ _ hβ.ne']
  have h : F / R * travel w / spatialWidth s * beta s =
      F*beta s * travel w / (R*spatialWidth s) := by
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [h]
  have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  linarith only [he,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ F*beta s by positivity)]

/-- The exponential band estimate (enc-band), simultaneously on any
countable family of cuts, by stopping at large gains and long displacements. -/
theorem estimate {a : ℝ} (ha : 0 < a) :
    ∃ B q : ℝ, 1 ≤ B ∧ 0 < q ∧ ∀ K : ℝ, 0 ≤ K →
      ∀ᶠ k : ℕ in atTop, ∀ s : ℝ≥0, 1 ≤ s → 1 ≤ beta s → 1 ≤ spatialWidth s →
      ∀ (u : ℝ) (S : Set ℝ), S.Countable →
      ∀ (c : ℤ) (D : Box), (∀ x ∈ D, |(x:ℝ)-c| ≤ K*k*spatialWidth s) →
      law.real (upper S D u s B q k)ᶜ ≤ exp (-(a*k)) := by
  obtain ⟨F,R,hF,hR,h⟩ := excess_rate ha
  have hF' := zero_lt_one.trans_le hF
  refine ⟨16*F,F/R,by linarith,by positivity,fun K hK => ?_⟩
  filter_upwards [h K hK,eventually_ge_atTop 1] with k he hk s hs hβ hw u S hS c D hD
  let S' := S ∪ Set.range (row u s)
  have hh : S'.Countable := hS.union (Set.countable_range _)
  apply le_trans _ (he s hs hβ hw u S' hh (fun i => Or.inr ⟨i,rfl⟩) c D hD)
  refine measureReal_mono ?_
  intro y hy
  by_contra hn
  apply hy
  intro a ha b hb hu hab ht x hx E hE w hw
  exact upper_of_value hF' hk (le_of_not_ge fun h =>
    hn ⟨a,Or.inl ha,b,Or.inl hb,hu,hab,ht,x,hx,E,hE,w,hw,h⟩)

def Margin (S : Set ℝ) (D : Box) (u t W L : ℝ) (y : Input) :=
  ∀ a ∈ S, ∀ b ∈ S, u ≤ a → a ≤ b → b ≤ t →
    ∀ x ∈ D, ∀ E ⊆ D, ∀ w, Path (read y a b E) x w →
      earned a b w ≤ L ∧ (W ≤ travel w → earned a b w ≤ -4*L)

theorem margin {y : Input} {W : ℝ} (h : y ∈ upper S D u s B q k)
    (hs : 0 < s) (hq : 0 < q) (hw : 5*B*k*spatialWidth s ≤ q*W) :
    Margin S D u (row u s k) W (B*k*beta s) y := by
  intro a ha b hb hu hab ht x hx E hE w hp
  have hv := h a ha b hb hu hab ht x hx E hE w hp
  have h₁ := spatialWidth_pos hs
  have h₂ := beta_pos s
  refine ⟨(div_le_iff₀ h₂).mp (hv.trans (sub_le_self _ (div_nonneg
    (mul_nonneg hq.le (travel_nonneg _)) h₁.le))),?_⟩
  intro hh
  have h₃ := (le_div_iff₀ h₁).mpr (hw.trans (mul_le_mul_of_nonneg_left hh hq.le))
  have h₄ := (div_le_iff₀ h₂).mp (hv.trans (sub_le_sub le_rfl h₃))
  linarith only [h₄]

end Band

end Coordinates

end Response

end
end KPZ
