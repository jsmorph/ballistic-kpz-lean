module

public import KPZ.Panels.Price
public import KPZ.Lower.Coordinates

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull

def Ends (c : Setup) (P r : ℕ) (ω : Inputs) (X : ℤ → ℤ) (N : ℕ) (a b : Marked) :=
  Active c P ω X N a ∧ Active c P ω X N b ∧ index c a ≤ r ∧ N ≤ index c b+r

def InPanel (c : Setup) (X : ℤ → ℤ) (N H i : ℕ) (v : Vertex) :=
  Through X v ∧ 2*layer c (endAt N H i) ≤ v.height ∧
    v.height ≤ 2*layer c (endAt N H (i+2))

variable {J P N k H i j : ℕ} {c : Setup} {X : ℤ → ℤ} {v : Vertex}

theorem panel_space (hv : Through X v) (hl : 2*layer c i ≤ v.height)
    (hu : v.height ≤ 2*layer c j) :
    |Lower.space c v - atRow c X i| ≤ (variation c X j:ℝ)-variation c X i+2 := by
  have := before_bounds v
  have h₁ : layer c i ≤ before v := by omega
  have h₂ : before v ≤ layer c j := by omega
  have hm : tileAt c X (before v) ∈ segment c X i j :=
    Finset.mem_image.mpr ⟨_,Finset.mem_Icc.mpr ⟨h₁,h₂⟩,rfl⟩
  have h₃ := piece_range ((layer_mono c).le_iff_le.mp (h₁.trans h₂)) hm
  change (colPath c X (before v)-atRow c X i).natAbs + _ ≤ _ at h₃
  have h₄ := abs_le.mp (col_near c hv)
  have h₅ : |(c.column v:ℝ)-atRow c X i|+(variation c X i:ℝ) ≤
      (variation c X j:ℝ)+1 := by
    exact_mod_cast (show |c.column v-atRow c X i|+(variation c X i:ℤ) ≤
      (variation c X j:ℤ)+1 by rw [← le_sub_iff_add_le,abs_le]; omega)
  rw [abs_le]
  have h₆ := Lower.space_bounds c v
  constructor <;> linarith [le_abs_self ((c.column v:ℝ)-atRow c X i),
    neg_le_abs ((c.column v:ℝ)-atRow c X i)]

theorem panel_ranges (c : Setup) (X : ℤ → ℤ) (hk : k ≤ N)
    (v w : ℕ → Vertex) (h : ∀ i < k, InPanel c X N H i (v i) ∧ InPanel c X N H i (w i)) :
    (N:ℝ)+(∑ i ∈ Finset.range k, |Lower.space c (w i)-Lower.space c (v i)|) ≤
      4*variation c X N+5*N := by
  let f (i : ℕ) := (variation c X (endAt N H i):ℝ)
  have hb := shift_le f k 2 (D := variation c X N) (fun i _ =>
    (sub_le_self _ (show 0 ≤ f i from Nat.cast_nonneg _)).trans
      (Nat.cast_le.mpr ((variation_mono c X).monotone (min_le_right _ _))))
  have hs : ∑ i ∈ Finset.range k, |Lower.space c (w i)-Lower.space c (v i)| ≤
      ∑ i ∈ Finset.range k, (2*(f (i+2)-f i)+4) := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨⟨hx,hl,hu⟩,⟨hy,hl',hu'⟩⟩ := h i (Finset.mem_range.mp hi)
    have hv := abs_le.mp (panel_space hx hl hu)
    have hw := abs_le.mp (panel_space hy hl' hu')
    unfold f
    rw [abs_le]
    constructor <;> linarith only [hv,hw]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
    Finset.card_range] at hs
  norm_num only [Nat.cast_ofNat] at hb
  linarith only [hs,hb,(Nat.cast_le (α := ℝ)).mpr hk]

theorem length_cuts {U : Ultrafilter ℕ} {C : ℕ → Setup} {κ K : ℝ}
    (hs : Spacing J P) (hκ : 0 < κ) (hK : Supports (U:Filter ℕ) C P κ K)
    (B r : ℕ → ℕ) (L : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in (U:Filter ℕ), OnEvents (inputs (C n).Λ)
      (fun N ω => ∀ X a b, steps X → (atRow (C n) X 0).natAbs ≤ B n →
        Ends (C n) P (r n) ω X N a b →
        debit (C n) X ω b-debit (C n) X ω a ≤ L*N →
        ∀ H k, k ≤ N → ∀ v w : ℕ → Vertex, (∀ i < k,
          InPanel (C n) X N H i (v i) ∧ InPanel (C n) X N H i (w i)) →
        (N:ℝ)+(∑ i ∈ Finset.range k, |Lower.space (C n) (w i)-Lower.space (C n) (v i)|) ≤
          D*N) := by
  obtain ⟨D,_,hd⟩ := regulation hs hκ hK B (L+1)
  refine ⟨4*D+5,by positivity,?_⟩
  filter_upwards [hd] with n hn
  apply hn.eventual_mono
  filter_upwards [payment_from_cuts (C n) P (r n) L] with N hp
  rintro ω hw X a b hx hx₀ ⟨ha,hb,hr,hr'⟩ hL H k hk v w h
  have hD := (hw X ⟨hx,hx₀,hp _ _ _ _ hx ha hb hr hr' hL⟩).1
  apply (panel_ranges (C n) X hk v w h).trans
  have hD' : (variation (C n) X N:ℝ) ≤ D*N := by exact_mod_cast hD
  linarith

end
end KPZ.Panels
