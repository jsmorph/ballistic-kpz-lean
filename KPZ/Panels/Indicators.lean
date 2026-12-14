module

public import KPZ.Panels.Tolerance
public import KPZ.Lattice.Simultaneous

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction KPZ.Lattice ProbabilityTheory
open scoped Classical

variable {Λ : ℕ} {p q : ℝ} {i : ℤ} {M n : ℕ}

theorem bit_indicator {Ω : Type*} (A : Ω → Prop) :
    (fun ω => bit (A ω)) = {ω | A ω}.indicator (1 : Ω → ℝ) := by
  ext ω
  by_cases h : A ω <;> simp [bit,Set.indicator,h]

theorem bit_measurable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Prop}
    (h : MeasurableSet {ω | A ω}) : Measurable (fun ω => bit (A ω)) := by
  rw [bit_indicator A]
  exact measurable_const.indicator h

theorem bit_uses {A : Inputs → Prop} {S : Set Point} (h : Uses S A) :
    Uses S (fun ω => bit (A ω)) := fun _ _ he => congrArg bit (h _ _ he)

theorem crowded_measurable {B : ℤ → Inputs → Prop}
    (h : ∀ i, MeasurableSet {ω | B i ω}) (q : ℝ) (M : ℕ) (i : ℤ) :
    MeasurableSet {ω | crowded q M (fun j => B j ω) i} :=
  measurableSet_lt measurable_const (Finset.measurable_fun_sum _ (fun j _ => bit_measurable (h j)))

def spread (T : Finset ℤ) :=
  (T : Set ℤ).Pairwise fun i j => 8 < (j-i).natAbs

theorem separated_selection (T : Finset ℤ) (h : 9*n < T.card) :
    ∃ S ⊆ T, S.card = n ∧ spread S := by
  have hx : ∃ k, n < (T.filter fun i => digit 8 i = k).card := by
    by_contra! he
    have ht := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (8+1)))
      (fun k => ∑ _i ∈ T.filter (fun i => digit 8 i = k), (1:ℕ)) n
      (fun i _ => by simpa using he i)
    rw [Finset.sum_fiberwise T (digit 8)] at ht
    simp only [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,Fintype.card_fin] at ht
    omega
  obtain ⟨k,hk⟩ := hx
  obtain ⟨S,hs,he⟩ := Finset.exists_subset_card_eq hk.le
  refine ⟨S,hs.trans (Finset.filter_subset _ _),he,?_⟩
  intro i hi j hj hne
  have h₁ := (Finset.mem_filter.mp (hs hi)).2
  have h₂ := (Finset.mem_filter.mp (hs hj)).2
  exact lt_of_not_ge fun h => hne (digit_inj (h₁.trans h₂.symm) h)

theorem crowded_prob {B : ℤ → Inputs → Prop} {D : ℤ → Set Point}
    (hm : ∀ i, MeasurableSet {ω | B i ω}) (hu : ∀ i, Uses (D i) (B i))
    (hd : ∀ i j, 8 < (j-i).natAbs → Disjoint (D i) (D j))
    (hp : ∀ i, (inputs Λ).real {ω | B i ω} ≤ p)
    (hn : 9*(n:ℝ) ≤ q*M) (i : ℤ) :
    (inputs Λ).real {ω | crowded q M (fun j => B j ω) i} ≤ 2^M * p^n := by
  let W := rowWins i M
  let F := W.powerset.filter fun T => T.card = n ∧ spread T
  let E (T : Finset ℤ) := ⋂ j ∈ T, {ω | B j ω}
  have h₁ : {ω | crowded q M (fun j => B j ω) i} ⊆ ⋃ T ∈ F, E T := by
    intro ω hω
    have ht : q*M < (W.filter fun j => B j ω).card := by
      change q*M < ∑ j ∈ W, bit (B j ω) at hω
      simpa only [bit,Finset.sum_boole] using hω
    have h : 9*n < (W.filter fun j => B j ω).card := by exact_mod_cast hn.trans_lt ht
    obtain ⟨S,hs,he,hS⟩ := separated_selection _ h
    have hw : S ⊆ W := hs.trans (Finset.filter_subset _ _)
    exact Set.mem_iUnion₂.mpr ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hw,he,hS⟩,
      Set.mem_iInter₂.mpr fun j hj => (Finset.mem_filter.mp (hs hj)).2⟩
  have h₂ (T : Finset ℤ) (hT : T ∈ F) : (inputs Λ).real (E T) ≤ p^n := by
    obtain ⟨he,hs⟩ := (Finset.mem_filter.mp hT).2
    let Y (j : T) := fun ω => bit (B j.val ω)
    have hi : iIndepFun Y (inputs Λ) :=
      Uses.iIndep (S := fun j : T => D j.val) (fun j => bit_uses (hu _))
        (fun j => bit_measurable (hm _))
        (fun j k hne => hd _ _ (hs j.prop k.prop (fun h => hne (Subtype.ext h)))) _
    have hj := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi T.attach
      (sets := fun _ => Set.Ioi 0) (fun _ _ => measurableSet_Ioi)
    have hh (j : T) : Y j ⁻¹' Set.Ioi 0 = {ω | B j.val ω} := by
      ext ω
      by_cases h : B j.val ω <;> simp [Y,bit,h]
    have hE : E T = ⋂ j ∈ T.attach, Y j ⁻¹' Set.Ioi 0 := by
      ext ω
      simp [E,hh]
    rw [Measure.real,hE,hj,ENNReal.toReal_prod,← he,← Finset.card_attach (s := T),
      ← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
    intro j _
    rw [hh]
    exact hp _
  have h₃ : F.card ≤ 2^M := (Finset.card_filter_le _ _).trans_eq
    (by rw [Finset.card_powerset,show W.card = M from card_rowWins i M])
  apply (measureReal_mono h₁ (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le F E).trans
  apply (Finset.sum_le_card_nsmul F _ (p^n) h₂).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₃)
    (pow_nonneg (measureReal_nonneg.trans (hp i)) _)

theorem bit_range {F : Point → Inputs → Prop} {D : Point → Set Point} {R : ℕ}
    (hm : ∀ i, MeasurableSet {ω | F i ω}) (hu : ∀ i, Uses (D i) (F i))
    (hd : ∀ i j, R < distance i j → Disjoint (D i) (D j)) (Λ : ℕ) :
    RangeBound (inputs Λ) (fun x ω => bit (F x ω)) R := by
  intro T ht
  exact Uses.iIndep (S := fun j : T => D j.val) (fun j => bit_uses (hu _))
    (fun j => bit_measurable (hm _))
    (fun j k hne => hd _ _ (ht j.prop k.prop (fun h => hne (Subtype.ext h)))) _

theorem bit_lists {F : Point → Inputs → Prop} {R : ℕ} {ε : ℝ}
    (hm : ∀ i, MeasurableSet {ω | F i ω})
    (hr : RangeBound (inputs Λ) (fun x ω => bit (F x ω)) R)
    (hp : ∀ i, (inputs Λ).real {ω | F i ω} ≤ p) (hε : 0 < ε) (z : Point) (b : ℕ) :
    ∀ᵐ ω ∂inputs Λ, ∀ᶠ L : ℕ in atTop,
      bestList z L b (fun y => bit (F y ω)) ≤
        (48*b*(R+1)^2*Real.sqrt p + ε)*(L+1) := by
  let Z := fun x ω => bit (F x ω)
  have hZ (x) : Measurable (Z x) := bit_measurable (hm x)
  have hb (x ω) : Z x ω ∈ Set.Icc 0 1 := ⟨bit_nonneg _,bit_le _⟩
  have he (i : Class R) (n : ℕ) :
      ∫ ω, classWeight Z i z n ω ∂inputs Λ ≤ (12*Real.sqrt p)*(n+1) := by
    let S := sites R i z n
    let E := above Z 0
    have h₁ (x) : E x = {ω | F x ω} := by
      ext ω
      by_cases h : F x ω <;> simp [Z,E,above,bit,h]
    have h₂ (x) (_ : x ∈ S) : MeasurableSet (E x) := (h₁ x).symm ▸ hm x
    have h₃ (x) (_ : x ∈ S) : (inputs Λ).real (E x) ≤ p := by rw [h₁]; exact hp _
    have h₄ : IndependentOn (inputs Λ) Z S := hr.sublattice (ball z n) i
    have h₅ := tally_bound (measureReal_nonneg.trans (hp z)) h₂ (h₄.joint h₃) z n
    have h₆ (ω) : classWeight Z i z n ω ≤ tally S z n E ω := by
      apply maximum_le
      intro T ht h
      have hu := h.le_tally ht E ω
      exact (Finset.sum_congr rfl fun x _ => show Z x ω = (E x).indicator 1 ω by
        rw [h₁]; exact congrFun (bit_indicator (F x)) ω).trans_le hu
    have hi := (classWeight_memLp (μ := inputs Λ) hZ hb i z n).integrable (by norm_num)
    exact (integral_mono hi (integrable_tally h₂) h₆).trans (h₅.trans_eq (by ring))
  rw [show 48*b*((R:ℝ)+1)^2*Real.sqrt p = 4*b*((R:ℝ)+1)^2*(12*Real.sqrt p) by ring]
  exact hr.eventual_lists hZ hb (by positivity) he hε b

theorem tour_best {f : Point → ℝ} {S : Finset Point} {z : Point} {L : ℕ}
    (ht : Tour z L S) (hf : ∀ y, 0 ≤ f y) :
    ∑ y ∈ S, f y ≤ bestList z L 1 f := by
  obtain ⟨w,rfl,hn,hc⟩ := Lower.as_list ht
  rw [List.sum_toFinset f hn]
  exact Valid.le_bestList (w := w) ⟨hc,List.nodup_iff_count_le_one.mp hn⟩ hf

end
end KPZ.Panels
