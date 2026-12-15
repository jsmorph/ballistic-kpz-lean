module

public import KPZ.SelectedPaths.Arms.Expectations

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower Sharp

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω η : Inputs} {g : Grid}
  {i j k t : ℤ} {u v w : Vertex} {q A B h ζ δ ε : ℝ}
  {d e : Wall g} {p : List Vertex}
  {a b : End g}
  {H L h₀ : ℕ} {x : Point}

open Panels

theorem flags_few (g : Grid) (ha : 0 ≤ A) (hb : 0 ≤ B) (hζ : 0 < ζ) (hd : 0 < δ)
    (hh : Room J h₀ ζ) :
    ∀ᶠ H : ℕ in atTop, ∀ m : ℕ, H = (m+1)*h₀ → ∀ c : Setup, FrameAt g c → 4*ζ ≤ mixedMean g c A B →
    OnEvents (inputs c.Λ) (fun L ω => ∀ x, ItineraryBound L x →
      ∑ i ∈ Finset.range L, Panels.bit (flag g c J h₀ H A B ζ (x i) ω) ≤ δ*L) := by
  let C := 48*((diameter g:ℝ)+1)^2
  let p := (δ/5/2 / C)^2
  have hc : 0 < C := by unfold C; positivity
  have hp : 0 < p := by unfold p; positivity
  have he : C*Real.sqrt p ≤ δ/5/2 := by
    rw [show Real.sqrt p = δ/5/2 / C from Real.sqrt_sq (by positivity)]
    exact (mul_div_cancel₀ _ hc.ne').le
  filter_upwards [eventually_ge_atTop 40,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (6003*(A+B)^2/(p*ζ^2)))] with H hH h'
  intro m hsize c hg hμ
  have hx := bit_tours (flag_measurable _ _ _ _ _ _ _ _) (flag_range hg hH J h₀ A B ζ)
    (flag_prob hg ha hb hζ hμ hh hsize hH hp h') (by positivity : 0 < δ/5) he
  have ht : Tendsto (fun L : ℕ => 4*L) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by simp; omega) tendsto_id
  apply (hx.reindex ht).eventual_mono
  filter_upwards [eventually_ge_atTop 1] with L hL
  intro ω hω x hi
  have hh := hω _ hi.2
  rw [Finset.sum_image hi.1.injOn,Nat.cast_mul,Nat.cast_ofNat] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left
    (show (1:ℝ) ≤ L by exact_mod_cast hL) hd.le]

theorem sum_lower (ha : 0 ≤ A) (hb : 0 ≤ B) (hH : 40 ≤ H)
    (g : Grid) (c : Setup) (x : Point) (ω : Inputs) :
    -(3*(A+B)*H) ≤ sumCost g c J h₀ H A B x ω := by
  apply le_trans _ (Finset.sum_le_sum (s := columns g H x)
    (fun i _ => (abs_le.mp (average_abs ha hb g c J h₀ i x.2 ω)).1))
  rw [Finset.sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right (columns_size g hH x).2 (add_nonneg ha hb)]

theorem flag_bound (ha : 0 ≤ A) (hb : 0 ≤ B) (hH : 40 ≤ H)
    (g : Grid) (c : Setup) (ζ : ℝ) (x : Point) (ω : Inputs) :
    ζ*H-(ζ+3*(A+B))*H*Panels.bit (flag g c J h₀ H A B ζ x ω) ≤ sumCost g c J h₀ H A B x ω := by
  by_cases h : flag g c J h₀ H A B ζ x ω
  · rw [Panels.bit,ite_eq_left h]
    linarith only [sum_lower (J := J) (h₀ := h₀) ha hb hH g c x ω]
  rw [Panels.bit,ite_eq_right h,mul_zero,sub_zero]
  exact le_of_not_gt h

def planned (g : Grid) (c : Setup) (J h₀ H : ℕ) (A B : ℝ) (a : Phases g)
    (x : Point) (ω : Inputs) :=
  ∑ i ∈ columns g H x, step c J h₀ a i x.2 A B ω

theorem planned_mean (g : Grid) (c : Setup) (H L : ℕ) (A B : ℝ) (x : ℕ → Point) (ω : Inputs) :
    ∑ l ∈ Finset.range L, sumCost g c J h₀ H A B (x l) ω =
      (∑ a, ∑ l ∈ Finset.range L, planned g c J h₀ H A B a (x l) ω)/Fintype.card (Phases g) := by
  rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sumCost]
  unfold planned average
  rw [Finset.sum_comm,Finset.sum_div]

theorem high_pair (ha : 0 ≤ A) (hb : 0 ≤ B) (hH : 40 ≤ H) (hζ : 0 < ζ)
    {x : ℕ → Point}
    (he : ∑ i ∈ Finset.range L, Panels.bit (flag g c J h₀ H A B ζ (x i) ω) ≤
      ζ/2/(ζ+3*(A+B))*L) :
    ∃ a, ζ/2*(L*H:ℝ) ≤ ∑ l ∈ Finset.range L, planned g c J h₀ H A B a (x l) ω := by
  have hx := Finset.sum_le_sum (s := Finset.range L)
    (fun i _ => flag_bound (J := J) (h₀ := h₀) ha hb hH g c ζ (x i) ω)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ← Finset.mul_sum,planned_mean] at hx
  have hc : 0 < ζ+3*(A+B) := by positivity
  have hu : ζ/2*(L*H:ℝ) ≤
      (∑ a, ∑ l ∈ Finset.range L, planned g c J h₀ H A B a (x l) ω)/Fintype.card (Phases g) := by
    have h' := mul_le_mul_of_nonneg_left he (mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) H))
    rw [mul_comm (ζ+3*(A+B)),mul_assoc,mul_assoc _ _ (_*(L:ℝ)),← mul_assoc (ζ+3*(A+B)),mul_div_cancel₀ _ hc.ne'] at h'
    linarith only [hx,h']
  by_contra! h
  rw [le_div_iff₀ (phases_pos g)] at hu
  let : NeZero g.rows := ⟨g.rows_pos.ne'⟩
  have hh := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Phases g))
    (fun a _ => h a)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] at hh
  exact hh.not_ge hu

end
end KPZ.SelectedPaths.Arms
