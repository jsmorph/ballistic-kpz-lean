module

public import KPZ.Panels.Slice
public import KPZ.Panels.Projection

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction KPZ.Lattice

def bandCost (J : ℕ) (S : Finset Point) (w : Point → ℝ) (i : ℕ) :=
  ∑ x ∈ S with (x.1-3*(J:ℤ)).toNat = i, w x

def spent (J : ℕ) (S : Finset Point) (w : Point → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, bandCost J S w i

def control (c : Setup) (P : ℕ) (ω : Inputs) (X : ℤ → ℤ) (N : ℕ)
    (κ f : ℝ) (F : ℕ → ℝ) :=
  ∀ a b, Active c P ω X N a → Active c P ω X N b → a.point.height ≤ b.point.height →
    κ*travel c a b ≤ debit c X ω b - debit c X ω a +
      f*((index c b:ℝ)+1-index c a) + F (index c b+1) - F (index c a)

variable {J P N i : ℕ} {c : Setup} {w : Point → ℝ} {X : ℤ → ℤ} {S : Finset Point}
  {ω : Inputs} {κ A ε f : ℝ} {a b : Marked} {F : ℕ → ℝ}

theorem spent_zero (J : ℕ) (S : Finset Point) (w : Point → ℝ) : spent J S w 0 = 0 := by
  simp [spent]

theorem spent_step (J : ℕ) (S : Finset Point) (w : Point → ℝ) (i : ℕ) :
    spent J S w (i+1) = spent J S w i + bandCost J S w i := Finset.sum_range_succ _ _

theorem spent_mono (J : ℕ) (S : Finset Point) (hw : ∀ x, 0 ≤ w x) :
    Monotone (spent J S w) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [spent_step]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hw _)

theorem spent_le (J : ℕ) (S : Finset Point) (hw : ∀ x, 0 ≤ w x) (n : ℕ) :
    spent J S w n ≤ ∑ x ∈ S, w x := by
  unfold spent bandCost
  rw [Finset.sum_fiberwise_eq_sum_filter S (Finset.range n) (fun x => (x.1-3*(J:ℤ)).toNat)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hw _)

theorem band_le (hw : ∀ x, 0 ≤ w x) {l h : ℤ}
    (hs : ∀ i ∈ Finset.Icc l h, (bandAt J c a,i) ∈ S) :
    ∑ i ∈ Finset.Icc l h, w (bandAt J c a,i) ≤ bandCost J S w (index c a) := by
  let g (i : ℤ) : Point := (bandAt J c a,i)
  let T := S.filter fun x => (x.1-3*(J:ℤ)).toNat = index c a
  have ht : (Finset.Icc l h).image g ⊆ T := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨hs i hi,by simp [g,bandAt,index]⟩
  have he := Finset.sum_le_sum_of_subset_of_nonneg (f := w) ht (fun _ _ _ => hw _)
  rw [Finset.sum_image (by intro i _ j _ hij; exact congrArg Prod.snd hij)] at he
  exact he

theorem anchor (hs : Spacing J P) (ω : Inputs) (hX : steps X)
    (hi : i+2*J < N) (c : Setup) :
    ∃ a, Active c P ω X N a ∧ i ≤ index c a ∧ index c a ≤ i+2*J ∧
      |c.column a.point-atRow c X i| ≤ 2*(J:ℤ) := by
  obtain ⟨a,ha,ht,hr,hx⟩ := future hs ω hX c (layer c i)
  have h₁ : moment c (layer c i) ≤ c.row a.point := c.row_mono ht
  rw [moment_layer] at h₁ hr
  refine ⟨a,⟨ha,height_start (c := c) (by omega),height_end (c := c) (by omega)⟩,?_,?_,hx⟩ <;>
    unfold index <;> omega

theorem short_control (hX : steps X) (hw : ∀ x, 0 ≤ w x)
    (hp : ∀ s l h, ∀ u : Piece c J P s l h ω, l ≤ h →
      κ*travel c u.a u.b ≤ u.q + f + ∑ i ∈ Finset.Icc l h, w (s,i))
    (ha : Active c P ω X N a) (hb : Active c P ω X N b)
    (ht : a.point.height ≤ b.point.height) (hr : index c b ≤ index c a+6*J) :
    κ*travel c a b ≤ debit c X ω b-debit c X ω a + f +
      bandCost J (cells c X N (4*J)) w (index c a) := by
  obtain ⟨l,h,u,hl,he,he',hq,h⟩ := slice hX ha hb ht hr
  have hv := hp _ _ _ u hl
  rw [he,he',hq] at hv
  exact hv.trans (add_le_add le_rfl (band_le hw h))

theorem travel_triangle (c : Setup) (a b d : Marked) :
    travel c a d ≤ travel c a b + travel c b d := by
  rw [add_comm]
  exact abs_sub_le _ _ _

theorem joint_control (hs : Spacing J P) (hX : steps X) (hκ : 0 ≤ κ) (hf : 0 ≤ f)
    (hw : ∀ x, 0 ≤ w x)
    (hp : ∀ s l h, ∀ u : Piece c J P s l h ω, l ≤ h →
      κ*travel c u.a u.b ≤ u.q + f + ∑ i ∈ Finset.Icc l h, w (s,i)) (N : ℕ) :
    control c P ω X N κ f (spent J (cells c X N (4*J)) w) := by
  let S := cells c X N (4*J)
  let F := spent J S w
  have hm : Monotone F := spent_mono J S hw
  have he (i : ℕ) : F (i+1) = F i + bandCost J S w i := spent_step _ _ _ _
  intro a b ha hb ht
  have hnum := index_le c ht
  obtain ⟨n,hn⟩ : ∃ n : ℕ, index c b ≤ index c a+n := ⟨index c b,by omega⟩
  change κ*travel c a b ≤ _ + F (index c b+1) - F (index c a)
  clear hnum
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    have h₁ := index_le c ht
    by_cases hshort : index c b ≤ index c a+6*J
    · have ha' := short_control hX hw hp ha hb ht hshort
      have h₁' : (index c a:ℝ) ≤ index c b := by exact_mod_cast h₁
      have hh := hm (Nat.succ_le_succ h₁)
      rw [he] at hh
      dsimp only [S] at hh
      linarith only [ha',hh,mul_le_mul_of_nonneg_left h₁' hf]
    have := hs.large
    have := hb.le
    obtain ⟨d,hd,hd₁,hd₂,_⟩ := anchor hs ω hX
      (i := index c a+1) (N := N) (by omega) c
    have ht₁ := (index_lt ha hd hd₁).le
    have ht₂ := (index_lt hd hb (by omega)).le
    have had := short_control hX hw hp ha hd ht₁ (by omega)
    have hdb := ih (n-1) (by omega) d hd ht₂ (by omega)
    have ht' := mul_le_mul_of_nonneg_left (travel_triangle c a d b) hκ
    have hlt : (index c a:ℝ)+1 ≤ index c d := by exact_mod_cast hd₁
    have hh := hm hd₁
    rw [he] at hh
    dsimp only [S] at hh
    linarith only [had,hdb,ht',hh,mul_le_mul_of_nonneg_left hlt hf]

def Budget (c : Setup) (P : ℕ) (ω : Inputs) (X : ℤ → ℤ) (N : ℕ) (κ f Z : ℝ) :=
  ∃ F : ℕ → ℝ, Monotone F ∧ F 0 = 0 ∧ F (N+1) ≤ Z ∧ control c P ω X N κ f F

def DebitBound (c : Setup) (P : ℕ) (ω : Inputs) (X : ℤ → ℤ) (N : ℕ) (Z : ℝ) :=
  ∃ F : ℕ → ℝ, Monotone F ∧ F 0 = 0 ∧ F (N+1) ≤ Z ∧
    ∀ a b, Active c P ω X N a → Active c P ω X N b → a.point.height ≤ b.point.height →
      debit c X ω a - debit c X ω b ≤ F (index c b+1) - F (index c a)

theorem Budget.mono {Z U : ℝ} (h : Budget c P ω X N κ f Z) (hu : Z ≤ U) :
    Budget c P ω X N κ f U := by
  obtain ⟨F,hF,h₀,h₁,h⟩ := h
  exact ⟨F,hF,h₀,h₁.trans hu,h⟩

theorem Budget.pay_fee {Z U : ℝ} (h : Budget c P ω X N κ f Z) (hf : 0 ≤ f)
    (hu : f*(N+1)+Z ≤ U) : Budget c P ω X N κ 0 U := by
  obtain ⟨F,hF,h₀,h₁,h⟩ := h
  let G (i : ℕ) := f*i + F i
  refine ⟨G,fun i j hij => add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hf)
    (hF hij),by simp [G,h₀],?_,?_⟩
  · unfold G
    push_cast
    linarith only [h₁,hu]
  intro a b ha hb ht
  unfold G
  push_cast
  linarith only [h a b ha hb ht]

theorem Budget.negative {Z : ℝ} (h : Budget c P ω X N κ 0 Z) (hκ : 0 ≤ κ) :
    DebitBound c P ω X N Z := by
  obtain ⟨F,hF,h₀,h₁,h⟩ := h
  refine ⟨F,hF,h₀,h₁,?_⟩
  intro a b ha hb ht
  linarith only [h a b ha hb ht,mul_nonneg hκ
    (show 0 ≤ travel c a b from abs_nonneg _)]

theorem Projects.applies (hs : Spacing J P) (hκ : 0 ≤ κ) (hf : 0 ≤ f)
    {L₀ : ℕ} (hp : Projects c J P κ A f ε L₀ ω) :
    ∀ L ≥ L₀, ∀ X N, steps X → Tour 0 L (cells c X N (4*J)) →
      Budget c P ω X N κ f
        (ε*(L+1) + 3*∑ x ∈ cells c X N (4*J), high A (bill c P x ω)) := by
  obtain ⟨w,hw,he,ht⟩ := hp
  intro L hl X N hX hT
  have hL := ht L hl
  exact ⟨_,spent_mono J _ hw,spent_zero _ _ _,(spent_le J _ hw _).trans (hL _ hT),
    joint_control hs hX hκ hf hw he N⟩

end
end KPZ.Panels
