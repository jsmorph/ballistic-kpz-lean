module

public import KPZ.Response.MeshCost
public import KPZ.Response.MeshScales

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

/-- The estimate (sq-mixed) for each sufficiently large time, with the list
and the prices varying over the full window. -/
def MixedPrices (P : Measure Heights) : Prop :=
  ∃ b δ E : ℝ, 0 < b ∧ 0 < δ ∧ 0 < E ∧ ∀ᶠ n : ℕ in atTop,
    MixedAt P ⌊(n:ℝ)^b * spatialWidth n⌋₊ (E*spatialWidth n*(n:ℝ)^(-δ))

/-- The bound (sq-block) after multiplication by the total block length. -/
def SquareBlocks (P : Measure Heights) (V : ℝ≥0) : Prop :=
  ∃ γ B : ℝ, 0 < γ ∧ 0 < B ∧ ∀ ℓ m : ℕ, 0 < ℓ → 0 < m →
    ∀ a, NormBound P (blockSquares V ℓ m a) 2
      (m*ℓ*(B*((m:ℝ)^(-γ)+(ℓ:ℝ)^(-γ))))

variable {P : Measure Heights} [IsProbabilityMeasure P] {V : ℝ≥0} {m ℓ k q : ℕ}
  {A B γ : ℝ}

omit [IsProbabilityMeasure P] in
theorem RoundingBound.mono {r : ℕ} (h : RoundingBound P r A) (hB : A ≤ B) :
    RoundingBound P r B := by
  intro I hI z f k D hk hD hc hz
  exact (h I hI z f k D hk hD hc hz).trans (by gcongr)

private theorem block_rate (hB : 0 < B) (hγ : 0 < γ) (hq : 4 ≤ (q:ℝ)*γ)
    (hk : 1 ≤ (k:ℝ)) (hl : k^q ≤ ℓ) :
    B*(((k^q:ℕ):ℝ)^(-γ)+(ℓ:ℝ)^(-γ)) ≤ 2*B/k^4 := by
  have hk' := zero_lt_one.trans_le hk
  have hm : 0 < ((k^q:ℕ):ℝ) := by rw [Nat.cast_pow]; positivity
  have h₁ := Real.rpow_le_rpow_of_nonpos hm (Nat.cast_le (α := ℝ) |>.mpr hl) (neg_nonpos.mpr hγ.le)
  have h₂ : ((k^q:ℕ):ℝ)^(-γ) ≤ 1/(k:ℝ)^4 := by
    rw [Real.rpow_neg hm.le,← one_div,Nat.cast_pow,← Real.rpow_natCast_mul hk'.le]
    apply one_div_le_one_div_of_le (by positivity)
    simpa using rpow_le_rpow_of_exponent_le hk hq
  exact (mul_le_mul_of_nonneg_left (add_le_add h₂ (h₁.trans h₂)) hB.le).trans_eq (by ring)

private theorem common_bounds (hP : Diffusive P)
    (ht : ∀ i, MeasurePreserving (translate i) P P)
    (hc : ∀ i, (∫ x, walk i x ∂P) = 0) {r : ℕ} (hr : 3 ≤ r) (V : ℝ≥0) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ WalkBounds P C ∧ WalkBounds (walkLaw V) C ∧
      RoundingBound P r A ∧ RoundingBound (walkLaw V) r A := by
  obtain ⟨C,hC,h₁⟩ := hP.bounds ht hc
  obtain ⟨D,hD,h₂⟩ := (diffusive_walk V).bounds (translate_law V) (walk_mean V)
  obtain ⟨A,hA,h₃⟩ := hP.rounding ht hr
  obtain ⟨B,hB,h₄⟩ := (diffusive_walk V).rounding (translate_law V) hr
  exact ⟨max A B,max C D,by positivity,by positivity,h₁.mono (le_max_left _ _),
    h₂.mono (le_max_right _ _),h₃.mono (le_max_left _ _),h₄.mono (le_max_right _ _)⟩

theorem Diffusive.comparison (hP : Diffusive P)
    (ht : ∀ i, MeasurePreserving (translate i) P P)
    (hc : ∀ i, (∫ x, walk i x ∂P) = 0) (hg : BetaGrowth)
    (hm : MixedPrices P) (hs : SquareBlocks P V) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      PriceComparison P walk (walkLaw V) walk ⌊(n:ℝ)^η * spatialWidth n⌋₊
        (K * (n:ℝ)^(-η) * √(spatialWidth n)) := by
  obtain ⟨b,δ,E,hb,hδ,hE,hm⟩ := hm
  obtain ⟨γ,B,hγ,hB,hs⟩ := hs
  obtain ⟨q,hq⟩ := exists_nat_ge (4/γ)
  obtain ⟨η,r,hη,hr,he⟩ := price_exponents hg hb hδ q
  obtain ⟨A,C,hA,hC,h₁,h₂,h₃,h₄⟩ := common_bounds hP ht hc hr V
  let K := meshConstant V A B C E r
  have hK : 0 < K := meshConstant_pos V hA hB hC hE r
  refine ⟨η,K,hη,hK,?_⟩
  filter_upwards [eventually_gt_atTop 0,hm,he] with n hn hm' hk'
  obtain ⟨k,hk,hlo,hhi,hwidth,hδ',hcard⟩ := hk'
  let m := k^q
  have hk₀ := zero_lt_one.trans_le hk
  have hm₀ : 0 < m := pow_pos (Nat.cast_pos (α := ℝ) |>.mp hk₀) _
  have hW := width_pos_nat hn
  have hn' : 0 < (n:ℝ) := by positivity
  obtain ⟨ℓ,hl,hl',hL,hU⟩ := mesh_step (m := m) hk hm₀ (by simpa [m] using hwidth)
  have hℓ := hm₀.trans_le hl
  have hT : ⌊(n:ℝ)^η * spatialWidth n⌋₊ ≤ k^21*(m*ℓ) := by
    rw [← Nat.cast_le (α := ℝ)]
    exact (Nat.floor_le (by positivity)).trans ((mul_le_mul_of_nonneg_right hlo hW.le).trans hL)
  have hR : k^21*(m*ℓ) ≤ ⌊(n:ℝ)^b * spatialWidth n⌋₊ :=
    Nat.le_floor (hU.trans (mul_le_mul_of_nonneg_right hhi hW.le))
  have hε : E*spatialWidth n*(n:ℝ)^(-δ) ≤ E*(√(spatialWidth n))^2/((m:ℝ)^2*k^48) := by
    rw [sq_sqrt hW.le,rpow_neg hn'.le,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by simpa [m] using hδ')
  have hB' := block_rate hB hγ ((div_le_iff₀ hγ).mp hq) hk hl
  refine ⟨h₁.integrable,h₂.integrable,?_⟩
  intro I hi hI f
  have hi' := (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hi)).trans hcard
  have hh := compare_on_grid h₁ h₂ h₃ h₄ hm' (hs ℓ m hℓ hm₀)
    (by positivity : 0 < √(spatialWidth n)/(k:ℝ)^2)
    (by positivity : 0 < √(spatialWidth n)/(m*(k:ℝ)^24)) hℓ hm₀ hk₀ hT hR hi hI hi' f
  rw [Nat.cast_pow k 21] at hh
  apply (hh.trans (mesh_cost V hA hB hC hE hk (sqrt_pos.mpr hW) hm₀ hI hi'
    (by rw [sq_sqrt hW.le]; exact hl') hε hB')).trans
  change K * _ ≤ _
  rw [rpow_neg hn'.le,mul_assoc,mul_comm _ (√_),← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sqrt_nonneg _)
    (by positivity) hlo) hK.le

variable {ρ : ProbabilityMeasure Equilibrium.Profile}

theorem stationaryLaw_centered (hρ : StationarySlopes ρ) (i : ℤ) :
    (∫ x, walk i x ∂stationaryLaw ρ) = 0 := by
  rw [← integral_preserving (realSlopes_law ρ) (measurable_walk _)]
  simp_rw [walk_realSlopes]
  exact (Equilibrium.centered_pin hρ.integrable hρ.centered i).2

theorem PriceComparison.pinned_left {R : ℕ} {ε : ℝ}
    (h : PriceComparison (stationaryLaw ρ) walk (walkLaw V) walk R ε) :
    PriceComparison (ρ : Measure Equilibrium.Profile) pinned (walkLaw V) walk R ε := by
  constructor
  · intro i
    have he : walk i ∘ realSlopes = pinned i := funext fun x => walk_realSlopes x i
    rw [← he]
    exact (realSlopes_law ρ).integrable_comp_of_integrable (h.left i)
  · exact h.right
  · intro I hi hI f
    have hh := h.close I hi hI f
    rw [← integral_preserving (realSlopes_law ρ) (measurable_pricedMax measurable_walk hI f)] at hh
    simpa only [pricedMax,walk_realSlopes] using hh

/-- The arbitrary-price comparison (sq-prices) from (sq-mixed), (sq-block),
and the stationary one-site bounds in (sq-scale). -/
theorem gaussian_prices (hρ : StationarySlopes ρ) (hg : BetaGrowth)
    (hd : Diffusive (stationaryLaw ρ)) (hm : MixedPrices (stationaryLaw ρ))
    (hs : SquareBlocks (stationaryLaw ρ) V) : GaussianPrices ρ V := by
  obtain ⟨η,K,hη,hK,h⟩ := hd.comparison (stationaryLaw_translate hρ)
    (stationaryLaw_centered hρ) hg hm hs
  exact ⟨η,η,K,hη,hη,hK,h.mono fun _ hn => hn.pinned_left⟩

end Response

end
end KPZ
