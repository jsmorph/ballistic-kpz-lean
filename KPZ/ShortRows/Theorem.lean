module

public import KPZ.ShortRows.Shell

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Shell

abbrev Targets (ι : Row → Type) (r : ℝ≥0) (D δ : ℝ) :=
  Bool → ∀ i, Data (ι i) r D δ

variable {ι : Row → Type} {D δ H e η C p : ℝ} {ℓ : ℕ} {S : Set ℝ} {w : Window}

def Success (d : Targets ι (2^ℓ) D δ) (S : Set ℝ) (H e : ℝ)
    (w : Window) (s : Row → ℝ) (y z : Pair) :=
  ∀ b c i, Outcome (d (Row.label i b c) i) S (i.start (2^ℓ)) (i.stop (2^ℓ)) (s i) H e
    (assignment w.box b c y) (assignment w.box b c z)

/-- The test sees only the two consecutive shells.  The change acts on the
two original arrays before the assignment of the inner and outer labels. -/
structure Trial (S : Set ℝ) (D δ H e η C p : ℝ) (ℓ : ℕ) (w : Window) where
  saving : Row → ℝ
  large : ∀ i, 10*H ≤ saving i
  bound : ∀ i, saving i ≤ C
  test : Set Pair
  measurable : MeasurableSet test
  localRows : Local (Recipe.Config.rows ℓ) (fun y => y ∈ test)
  fail : freshLaw.real testᶜ ≤ η
  modify : Modification (Recipe.Config.rows ℓ) (Recipe.Config.scope ℓ w) C
  chance : ∀ᵐ y ∂freshLaw, y ∈ test → ∀ (ι : Row → Type) (d : Targets ι (2^ℓ) D δ),
    p ≤ modify.ν.real {z | Success d S H e w saving y (modify.act (y,z))}

namespace Recipe

variable {P : Recipe D} {m : ℕ}

def sizeBound (P : Recipe D) (K : ℕ) :=
  max ((P.feeBound K^(4*count D K))^2) (4*P.score (P.next (base K))*K)

theorem sizeBound_ge (P : Recipe D) (K : ℕ) : 1 ≤ P.sizeBound K :=
  (one_le_pow₀ (one_le_pow₀ (P.fee_ge K))).trans (le_max_left _ _)

theorem Config.trial (h : P.Config δ H e m ℓ)
    (hη : 16*((1+count D (2^m):ℝ)*P.risk (2^m)) ≤ η)
    (hr : w.radius = 2^ℓ) (hw : ⌊(D+1)*spatialWidth (2^ℓ)⌋₊ ≤ w.width)
    (ha : ∀ i : ℤ, (i:ℝ) ∈ S) (hs : S.Countable) (hy : ∀ᵐ y ∂law, Annulus.Sampled S y) :
    Nonempty (Trial S D δ H e η (P.sizeBound (2^m)) (Sampler.chance (4*count D (2^m))) ℓ w) := by
  let K : ℕ := 2^m
  let n := 4*count D K
  let B := h.bundle hr ha hs hy hw
  have hn : Fintype.card B.Entry ≤ n := B.card fun i =>
    (h.ready i).card (i.integral h.large)
  obtain ⟨a⟩ := Sampler.exists_sampler (P.fee_ge K) B.op Finset.univ
  have hd := pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans (P.fee_ge K)) _)
    (pow_le_pow_right₀ (P.fee_ge K) hn) 2
  let m' := a.modify B.contained B.small (hd.trans (le_max_left _ (4*P.score (P.next (base K))*K)))
  have hp := Bundle.succeeds (B := B) a hn hd (hy.mono fun _ t => t.toSound)
  have hh : 0 ≤ P.risk K := mul_nonneg (zero_le_one.trans P.constant) (exp_pos _).le
  refine ⟨fun i => (h.layout i).saving,fun i => (h.layout i).enough,
    fun i => ((h.ready i).bounded _).trans (le_max_right _ _),Bundle.good a,
    Bundle.good_measurable a,Bundle.good_local a,(Bundle.good_bound a hn hh).trans hη,m',?_⟩
  filter_upwards [hp] with y ht hg ι d
  apply le_trans (ht hg ι d)
  apply measureReal_mono (μ := m'.ν)
  intro z hz b c i
  rw [← h.last i]
  exact hz b c i

end Recipe

/-- The short-row estimate of §30 for dyadic shells.  The probability
and density bound are uniform in the widths, countable cuts, and targets. -/
theorem short_rows (hD : 2 ≤ D) (hδ : 0 < δ) (hd : δ ≤ 1) (hH : D+1 ≤ H)
    (he : 0 < e) (hf : 20*e ≤ δ) (hη : 0 < η) :
    ∃ C p : ℝ, 1 ≤ C ∧ 0 < p ∧ ∀ᶠ ℓ : ℕ in atTop,
    ∀ w : Window, w.radius = 2^ℓ → ⌊(D+1)*spatialWidth (2^ℓ)⌋₊ ≤ w.width →
    ∀ S : Set ℝ, (∀ i : ℤ, (i:ℝ) ∈ S) → S.Countable →
      (∀ᵐ y ∂law, Annulus.Sampled S y) → Nonempty (Trial S D δ H e η C p ℓ w) := by
  obtain ⟨P⟩ := recipe hD
  obtain ⟨m,h₁,h₂⟩ := P.parameters hδ hd hH he hf hη
  exact ⟨_,_,P.sizeBound_ge (2^m),Sampler.chance_pos (4*Recipe.count D (2^m)),
    h₂.mono fun _ h _ hr hw _ ha hs hy => h.trial h₁ hr hw ha hs hy⟩

end
end KPZ.ShortRows
