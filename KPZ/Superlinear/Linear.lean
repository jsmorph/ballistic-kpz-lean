module

public import KPZ.Superlinear.Prices

@[expose] public section

namespace KPZ.Superlinear

open MeasureTheory Filter Topology Real
open Fields Calibration Fields.Contact PressureBlocks PressureBlocks.Dyad
open scoped NNReal ENNReal
noncomputable section

variable {α p q x y ε K : ℝ} {i j : ℕ}

/-- Prices whose secant slopes vary by a vanishing relative amount on
intervals expanding in both directions from a contact price. -/
structure Linear (α : ℝ) extends Setup α where
  l : Filter ℕ
  ne : l.NeBot
  large : l ≤ atTop
  touch : ∀ᶠ i : ℕ in l, Touch α i
  low : ℕ → ℝ
  high : ℕ → ℝ
  pos : ∀ i, 0 < low i
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, low i ≤ ε*price α i
  big : ∀ M : ℝ, 0 < M → ∀ᶠ i in l, M*price α i ≤ high i
  near : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, slope (high i) ≤ (1+ε)*slope (low i)

theorem linear_of_failure (A : Setup α) (hs : BoundedGaps (Touch α))
    (hl : ∀ u : ℝ, 0 < u → u ≤ 1 → 0 < loss u) (h : ¬ SuperlinearLoss) :
    Nonempty (Linear α) := by
  have hh (n : ℕ) := prices A hs hl h n
    (le_add_of_nonneg_left (Nat.cast_nonneg n) : 1 ≤ (n:ℝ)+1) (by positivity : 0 < 1/((n:ℝ)+1))
  choose f a b hf hc hp ha hb hx using hh
  have ht : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  obtain ⟨g,hg,hg'⟩ := strictMono_subseq_of_tendsto_atTop ht
  let u := f ∘ g
  let v : ℕ → ℕ := Function.invFun u
  have hv : Function.LeftInverse v u := Function.leftInverse_invFun hg'.injective
  let l := Filter.map u atTop
  have hu : Tendsto u atTop atTop := ht.comp hg.tendsto_atTop
  have he (M : ℝ) : ∀ᶠ i : ℕ in atTop, M ≤ (g i:ℝ) + 1 := by
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hg.tendsto_atTop).eventually_ge_atTop M]
      with i hi
    exact hi.trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨⟨A,l,by unfold l; infer_instance,hu,eventually_map.mpr (.of_forall fun i => hc (g i)),
    a ∘ (g ∘ v),b ∘ (g ∘ v),fun i => hp _,?_,?_,?_⟩⟩
  · intro ε hε
    apply eventually_map.mpr
    filter_upwards [he (1/ε)] with i hi
    simp only [Function.comp_apply,hv i]
    have he := (div_le_iff₀' hε).mp hi
    have hh := mul_le_mul_of_nonneg_left (ha (g i)) hε.le
    rw [← mul_assoc] at hh
    exact (le_mul_of_one_le_left (hp _).le he).trans hh
  · intro M hM
    apply eventually_map.mpr
    filter_upwards [he M] with i hi
    simp only [Function.comp_apply,hv i]
    exact (mul_le_mul_of_nonneg_right hi (price_pos _ _).le).trans (hb (g i))
  intro ε hε
  apply eventually_map.mpr
  filter_upwards [he (1/ε)] with i hi
  simp only [Function.comp_apply,hv i]
  have h₁ : 1/((g i:ℝ)+1) ≤ ε :=
    (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀' hε).mp hi)
  exact (hx (g i)).trans (mul_le_mul_of_nonneg_right (by linarith only [h₁]) (slope_pos (hp _)).le)

namespace Linear

variable (F : Linear α)

theorem eventually {P : ℕ → Prop} (h : ∀ᶠ i in atTop, P i) : ∀ᶠ i in F.l, P i :=
  h.filter_mono F.large

end Linear

end
end KPZ.Superlinear
