module

public import KPZ.Savings.Total

@[expose] public section

namespace KPZ.Savings

open Penalty Comparison Junction KPZ.Lattice
noncomputable section

open MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {D L : ℕ} {k z : Point} {A B M : ℝ}

open scoped NNReal

variable {R m b : ℕ} {C u v τ : ℝ} {H : ℝ≥0} {g : ℝ → ℝ} {c : Bool}
  {p : Corner} {l : List Point}

variable {F : ℝ}

abbrev SweptLists (φ : Point → Corner) (τ : ℝ) (p : Corner) (u v : ℝ)
    (z : Point) (L b : ℕ) :=
  {w : List Point // Valid z L b w ∧ Cover φ τ p u v w.toFinset}

def swept (φ : Point → Corner) (τ : ℝ) (p : Corner) (u v : ℝ) (z : Point)
    (L b : ℕ) (f : Point → ℝ) :=
  ⨆ w : SweptLists φ τ p u v z L b, (w.val.map f).sum

variable {φ : Point → Corner} {f : Point → ℝ}

theorem swept_le (hu : 0 ≤ u) (hv : 0 ≤ v) {d : ℝ}
    (h : ∀ w, Valid z L b w → Cover φ τ p u v w.toFinset → (w.map f).sum ≤ d) :
    swept φ τ p u v z L b f ≤ d := by
  have : Nonempty (SweptLists φ τ p u v z L b) :=
    ⟨⟨[],by simp [Valid,Lattice.cost],by rw [List.toFinset_nil]; exact .empty p hu hv⟩⟩
  exact ciSup_le fun w => h _ w.prop.1 w.prop.2

theorem le_swept (hl : Valid z L b l) (hs : Cover φ τ p u v l.toFinset)
    (hf : ∀ x, 0 ≤ f x) : (l.map f).sum ≤ swept φ τ p u v z L b f := by
  apply le_ciSup (f := fun w : SweptLists φ τ p u v z L b => (w.val.map f).sum)
    _ ⟨l,hl,hs⟩
  exact ⟨_,by rintro _ ⟨w,rfl⟩; exact w.prop.1.upper hf⟩

theorem swept_nonneg (hu : 0 ≤ u) (hv : 0 ≤ v) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ swept φ τ p u v z L b f := by
  simpa only [List.map_nil,List.sum_nil] using le_swept (l := []) (z := z) (b := b) (L := L)
    (by simp [Valid,Lattice.cost]) (φ := φ) (τ := τ)
    (by rw [List.toFinset_nil]; exact .empty p hu hv) hf

theorem measurable_swept (hm : ∀ y, Measurable (Z y)) :
    Measurable (fun ω => swept φ τ p u v z L b (fun y => Z y ω)) := by
  apply Measurable.iSup
  intro w
  simp only [Finset.sum_list_map_count,nsmul_eq_mul]
  exact Finset.measurable_fun_sum _ fun y _ => measurable_const.mul (hm y)

variable (R : ℕ)

omit [MeasurableSpace Ω] in
theorem swept_total (hm : 0 < m) (hτ : 0 ≤ τ) (hg : LipschitzWith H g) (hA : 0 < A)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (c : Bool) (p : Corner) (z : Point) (L b : ℕ)
    (ω : Ω) (hn : ∀ y, 0 ≤ Z y ω) :
    swept (coords c g) τ p u v z L b (fun y => Lattice.high A (Z y ω)) ≤
      total Z R b L (clearance m τ H) A z (fun i => perm hm i c g)
        (corner (project R m p)) (extent m τ u v) ω :=
  swept_le hu hv fun _ hl hs => list_bound hm hτ hg hA.le hl hs ω hn R

theorem compression_mean (h : ∀ i : Junction.Class R, Grid μ (grid Z i) B C M)
    (hm : ∀ y, Measurable (Z y)) (hn : ∀ y ω, 0 ≤ Z y ω)
    (hF : 1 ≤ F) (hτ : 0 ≤ τ) (hg : LipschitzWith H g) (hA : 0 < A)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (c : Bool) (p : Corner) (z : Point) (L b : ℕ) :
    Integrable (fun ω => swept (coords c g) τ p u v z L b
      (fun y => Lattice.high A (Z y ω))) μ ∧
    (∫ ω, swept (coords c g) τ p u v z L b (fun y => Lattice.high A (Z y ω)) ∂μ) ≤
      leading R b C * (F*u+v/F) + lowerOrder R b ⌊F⌋₊ τ H C M * (1+(L+1)/A) := by
  have hd := Nat.floor_pos.mpr hF
  have hs (ω : Ω) := swept_total R hd hτ hg hA hu hv c p z L b ω (Z := Z) (fun _ => hn _ _)
  obtain ⟨hi,he⟩ := total_mean h hA b (clearance ⌊F⌋₊ τ H) z L
    (fun i => perm hd i c g) (corner (project R ⌊F⌋₊ p)) (extent ⌊F⌋₊ τ u v)
  have hm' : Measurable (fun ω => swept (coords c g) τ p u v z L b
      (fun y => Lattice.high A (Z y ω))) := measurable_swept
    (Z := fun y => Lattice.high A ∘ Z y) (fun y => (high_measurable A).comp (hm y))
  have hi' := hi.mono_nonneg hm'.aestronglyMeasurable (Eventually.of_forall
    fun _ => swept_nonneg hu hv (fun _ => high_nonneg hA.le _)) (Eventually.of_forall hs)
  exact ⟨hi',(integral_mono hi' hi hs).trans (he.trans (total_bound R b L H M
    (h (0,0)).positive.le hF hτ hA hu hv))⟩

theorem compression_eventual (h : ∀ i : Junction.Class R, Grid μ (grid Z i) B C M)
    (hn : ∀ y ω, 0 ≤ Z y ω)
    (hF : 1 ≤ F) (hτ : 0 ≤ τ) (hg : LipschitzWith H g) (hA : 0 < A)
    (c : Bool) (p : Corner) (z : Point) (b : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᶠ L : ℕ in atTop, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      swept (coords c g) τ p u v z L b (fun y => Lattice.high A (Z y ω)) ≤
        leading R b C * (F*u+v/F) + lowerOrder R b ⌊F⌋₊ τ H C M * (1+(L+1)/A) := by
  have hd := Nat.floor_pos.mpr hF
  filter_upwards [total_eventual h hA b (clearance ⌊F⌋₊ τ H) z (fun i => perm hd i c g)
    (corner (project R ⌊F⌋₊ p))] with ω hω
  filter_upwards [hω] with L hL
  intro u v hu hv
  exact (swept_total R hd hτ hg hA hu hv c p z L b ω (Z := Z) (fun _ => hn _ _)).trans
    ((hL _).trans (total_bound R b L H M (h (0,0)).positive.le hF hτ hA hu hv))

end
end KPZ.Savings
