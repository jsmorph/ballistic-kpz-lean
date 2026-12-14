module

public import KPZ.Lower.Coordinates

@[expose] public section

namespace KPZ.Lower

open MeasureTheory Filter Penalty Road Local Junction Tests Hull Realize
noncomputable section

variable {f : Filter ℕ} {C : ℕ → Setup} {c : Setup} {J P T : ℕ}
  {ξ h K u a p : ℝ} {j : ℤ} {ω : Inputs}

def tube (c : Setup) (u d : ℝ) := {v | |space c v - u*time c v| ≤ d}

theorem exact_path [f.NeBot] (hs : Spacing J P) (ha : (u,a) ∈ attainable f C P)
    (hi : Interior f C P u) (hξ : 0 < ξ) (hp : 0 < p) :
    ∃ δ > (0:ℝ), ∀ᶠ y in (atTop : Filter ℕ) ×ˢ f, ∀ j : ℤ, |(j:ℝ)-u*y.1| ≤ δ*y.1 →
      let c := C y.2
      let S := tube c u (ξ*y.1)
      (inputs c.Λ).real {ω | ¬accepts c P y.1 j ((a+ξ)*y.1) S
        (paths (cheapest c P y.1 j S ω)) ω} ≤ p := by
  obtain ⟨δ,hd,he⟩ := realize_joint hs ha hi (half_pos hξ) hp
  refine ⟨δ,hd,?_⟩
  filter_upwards [he,(tendsto_fst (f := (atTop : Filter ℕ)) (g := f)).eventually
    (eventual_small (1+|u|) (half_pos hξ))] with y hy ht j hj
  apply le_trans _ (hy j hj)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω hn ⟨q,w,hp,hq,hv⟩
  apply hn
  apply cheapest_spec
  refine ⟨q,w,hp,hq.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)),
    fun v h => tube_error _ v (hv v h) ht⟩
  linarith

theorem exact_fallback {ν : ℝ} (hs : Spacing J P) (hν : ν ≤ 1) (hv : 100002 ≤ (1-ν)*J)
    (hu : |u| < ν) (hξ : 0 < ξ) :
    ∃ δ > (0:ℝ), ∀ᶠ T : ℕ in atTop, ∀ j : ℤ, |(j:ℝ)-u*T| ≤ δ*T →
      ∀ c : Setup, ∃ w, Plan J 0 (finish T j) w ∧ ∀ ω,
        let S := tube c u (ξ*T)
        accepts c P T j (c.chargeList P w ω) S (paths (cheapest c P T j S ω)) ω := by
  obtain ⟨δ,hd,he⟩ := fallback hs hν hv hu (half_pos hξ)
  refine ⟨δ,hd,?_⟩
  filter_upwards [he,eventual_small (1+|u|) (half_pos hξ)] with T he ht j hj c
  obtain ⟨w,hw,h⟩ := he j hj c
  refine ⟨w,hw,?_⟩
  intro ω
  obtain ⟨q,hp,hq,hv⟩ := accepts_iff.mp (h ω)
  exact cheapest_spec ⟨q,_,hp,hq,fun v hv' => tube_error _ v (hv _ hv') ht⟩

theorem exact_lower {U : Ultrafilter ℕ} (hs : Spacing J P)
    (hK : Supports (U:Filter ℕ) C P h K) (R : ℕ) (hξ : 0 < ξ) (hp : 0 < p) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ), ∀ z : Point,
      let c := C n
      let S := c.square z (R*T)
      ∃ E : Inputs → Prop, Measurable E ∧ Uses (region c P S) E ∧
        (inputs c.Λ).real {ω | E ω} ≤ p ∧
        ∀ ω, ¬E ω → ∀ x y a b q w,
          c.Available P x ω a → c.Available P y ω b → c.Follows ω a b q w →
          (∀ v ∈ a.point::w, v ∈ S) →
          h * (space c b.point - space c a.point) - K * elapsed c.f a.point b.point - ξ*T ≤ q := by
  filter_upwards [local_lower hs hK (R+1) (half_pos hξ) hp,
    eventual_small (2*(|h|+|K|)) (half_pos hξ),eventually_ge_atTop 1] with T ht he ht'
  filter_upwards [ht] with n hn z
  let c := C n
  let S := c.square z (R*T)
  refine ⟨failure c P h K (ξ/2*T) S,failure_measurable _ _ _ _ _ _,
    failure_uses _ hs _ _ _ _,?_,?_⟩
  · have ha : S ⊆ c.around z ((R+1)*T) := fun v hv =>
      (Setup.square_tile hv).trans (by rw [add_mul]; omega)
    exact (measureReal_mono (failure_mono ha le_rfl) (measure_ne_top _ _)).trans (hn z)
  intro ω he' x y a b q w ha hb hw hS
  have hq : line h K (c.tile b.point)-line h K (c.tile a.point)-ξ/2*T ≤ q :=
    le_of_not_gt fun hq => he' ⟨x,y,a,b,q,w,ha,hb,hw,hS,hq⟩
  have ha' := abs_le.mp (linear_error c a.point h K)
  have hb' := abs_le.mp (linear_error c b.point h K)
  have htime : elapsed c.f a.point b.point = time c b.point-time c a.point := by
    rw [elapsed,time,time,sub_div]
  change h*(space c b.point-space c a.point)-K*elapsed c.f a.point b.point-ξ*T ≤ q
  rw [htime]
  unfold linear at ha' hb'
  linarith only [hq,ha'.1,hb'.2,he]

end
end KPZ.Lower
