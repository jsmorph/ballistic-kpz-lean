module

public import KPZ.Narrow.Dimensions

@[expose] public section

namespace KPZ.Narrow

open MeasureTheory Set Filter Penalty Road Local Junction KPZ.Lattice
open scoped Classical
noncomputable section

variable {x y z : Point} {f : Point → ℝ} {w : List Point}
  {c : Setup} {J P T : ℕ} {ω : Inputs} {K A : ℝ}

open Savings
variable {F : Filter ℕ} {C : ℕ → Setup} {ε : ℝ}

def largest (c : Setup) (P T : ℕ) (A : ℝ) (z : Point) (L b : ℕ) (ω : Inputs) :=
  bestList z L b (fun y => high A (c.saving P T y ω))

theorem largest_nonneg (c : Setup) (P T : ℕ) (hA : 0 ≤ A) (z : Point) (L b : ℕ) (ω : Inputs) :
    0 ≤ largest c P T A z L b ω := bestList_nonneg (fun _ => high_nonneg hA _) _ _ _

theorem transfer (c : Setup) (g : Grid) (hρ : 2*savingRadius P T < g.ρ)
    (hε : 0 < ε) (hA : 0 < A) {D : ℝ}
    (hu : ∀ n : ℕ, (∫ ω, Comparison.upRight n (g.gain c P T A ω) ∂inputs c.Λ) ≤ ε*n+D)
    (z : Point) (L b : ℕ) :
    Integrable (largest c P T A z L b) (inputs c.Λ) ∧
      (∫ ω, largest c P T A z L b ω ∂inputs c.Λ) ≤
        b*((2*savingRadius P T:ℕ)+1:ℝ)^2*(8388608*ε)*(L+1) := by
  obtain ⟨M,hM,hb⟩ := c.saving_bounded T
  let Z := fun y => high A ∘ c.saving P T y
  have hm (y) : Measurable (Z y) := (high_measurable _).comp (c.saving_measurable _ _ _)
  have hn (y ω) : 0 ≤ Z y ω := high_nonneg hA.le _
  have hh (y ω) : Z y ω ≤ M := by
    simp only [Z,Function.comp_apply,high]
    split
    · exact hb _ _ _
    exact hM
  have he (x y) : (inputs c.Λ).map (Z x) = (inputs c.Λ).map (Z y) := by
    unfold Z
    rw [← Measure.map_map (high_measurable _) (c.saving_measurable _ _ _),
      ← Measure.map_map (high_measurable _) (c.saving_measurable _ _ _),c.saving_map P T x y]
  obtain ⟨hi,ht⟩ := transfer_bestList ((c.saving_range P T).high A) hm hn hh he (f := g.site)
    (fun _ _ h => hρ.trans_le (g.site_gap h)) hε (Eventually.of_forall hu) z L b
  refine ⟨hi,ht.trans ?_⟩
  calc
    _ ≤ (b:ℝ)*((2*savingRadius P T:ℕ)+1:ℝ)^2*(1048576*ε*(8*L+8)) := by gcongr; norm_num
    _ = _ := by ring

theorem all_lists [F.NeBot] (hs : Spacing J P) (ht : 0 < T)
    (h₀ : (0,0) ∈ Hull.attainable F C P) (hε : 0 < ε) :
    ∀ᶠ A : ℝ in atTop, ∀ᶠ n in F, ∀ z L b,
      Integrable (largest (C n) P T A z L b) (inputs (C n).Λ) ∧
        (∫ ω, largest (C n) P T A z L b ω ∂inputs (C n).Λ) ≤ b*ε*(L+1) := by
  let ρ := 2*savingRadius P T + 1
  let H := ((2*savingRadius P T:ℕ)+1:ℝ)^2*8388608
  let δ := ε/H
  have hh : 0 < H := by unfold H; positivity
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk,hk₁,hk₂⟩ := Grid.dimensions P ρ hd
  obtain ⟨g,hm,hr,hj,hp,hs'⟩ := Grid.prepare hs ht h₀ (Nat.mul_pos hk hk)
    (show 0 < ρ from Nat.succ_pos _)
  have hρ : 2*savingRadius P T < g.ρ := hr ▸ Nat.lt_succ_self _
  rw [← hm] at hk₁
  rw [← hr] at hk₂
  have hb := g.budget_le hm hk₂
  filter_upwards [hs',eventually_gt_atTop 0,
    eventually_ge_atTop (4*collisionRate g.q (savingBound J P T)/δ)] with A hg hA hc
  filter_upwards [hg] with n hn z L b
  have hu := g.linear hd hb ((div_le_iff₀' hd).mp hc) hA
  obtain ⟨hi,he⟩ := transfer (C n) g hρ hd hA (fun m =>
    (g.chain_mean (C n) hs ht hj hp hρ (by exact_mod_cast hk : 0 < (k:ℝ)) hk₁ hA hn m).trans
      (hu m)) z L b
  refine ⟨hi,he.trans_eq ?_⟩
  rw [show (b:ℝ)*((2*savingRadius P T:ℕ)+1:ℝ)^2*(8388608*δ) = b*(H*δ) by unfold H; ring,
    show H*δ = ε by unfold δ; field_simp]

end
end KPZ.Narrow
