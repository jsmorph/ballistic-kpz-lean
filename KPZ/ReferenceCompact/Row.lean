module

public import KPZ.ReferenceCompact.Comparison
public import KPZ.ReferenceShape.FirstCrossing

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}

def Near (D u : ℝ) (β : Rate) : Prop :=
  β.val ∈ bulk ∧ |β.val-1/2| ≤ u/D

def Inner (D u : ℝ) (x : ℝ) : Prop :=
  x ∈ Icc (1/8:ℝ) (7/8) ∧ |x-1/2| ≤ 2*u/D

theorem Near.inner (hb : Near D u β) (hD : 1 ≤ D) (hu : 1 ≤ u)
    (hx : |x-β.val| ≤ 1/(8*D)) : Inner D u x := by
  have hd : 0 < D := by linarith
  constructor
  · have hl : 1/(8*D) ≤ (1:ℝ)/8 := by field_simp;linarith
    constructor <;> linarith only [hb.1.1,hb.1.2,hl,(abs_le.mp hx).1,(abs_le.mp hx).2]
  calc
    _ ≤ |x-β.val| + |β.val-1/2| := abs_sub_le _ _ _
    _ ≤ 1/(8*D) + u/D := add_le_add hx hb.2
    _ ≤ _ := by field_simp;linarith

theorem Near.bracket (hb : Near D u β) (hD : 1 ≤ D) (hu : 1 ≤ u) :
    ∃ α γ : Rate, β.val-α.val = 1/(8*D) ∧ γ.val-β.val = 1/(8*D) ∧
      Inner D u α.val ∧ Inner D u β.val ∧ Inner D u γ.val := by
  have hd : 0 < D := by linarith
  have hs : 0 < 1/(8*D) := by positivity
  have ha := hb.inner hD hu (x := β.val-1/(8*D)) (by
    rw [abs_le];constructor <;> linarith)
  have hc := hb.inner hD hu (x := β.val+1/(8*D)) (by
    rw [abs_le];constructor <;> linarith)
  refine ⟨⟨_,⟨by linarith [ha.1.1],by linarith [ha.1.2]⟩⟩,
    ⟨_,⟨by linarith [hc.1.1],by linarith [hc.1.2]⟩⟩,?_,?_,ha,
    hb.inner hD hu (by simpa using hs.le),hc⟩ <;> dsimp <;> ring

theorem Inner.denominator (h : Inner D u x) : 1/64 ≤ x*(1-x) := by
  nlinarith [h.1.1,h.1.2]

theorem Inner.slope (h : Inner D u β.val) :
    |Reference.slope β| ≤ 256*u/D := by
  have hx := β.property.1
  have hy := sub_pos.mpr β.property.2
  have he : Reference.slope β = 2*(β.val-1/2)/(β.val*(1-β.val)) := by
    unfold Reference.slope;field_simp;ring
  rw [he,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by positivity : 0 < β.val*(1-β.val))]
  have ht := (abs_nonneg _).trans h.2
  calc
    _ ≤ 2*(2*u/D)/(1/64) := by
      gcongr
      · exact h.2
      · exact h.denominator
    _ = _ := by ring

theorem row_upper (hb : Near D u β) (hD : 1 ≤ D) (hu : 1 ≤ u) (hk : |(k:ℝ)| ≤ D^2) :
    Except (process β) (exp (-u))
      (fun w => Reference.height 0 w k ≤ 264*u*D) := by
  obtain ⟨α,γ,ha,hc,h₁,_,h₃⟩ := hb.bracket hD hu
  have hd : 0 < D := by linarith
  have h (b : Rate) (hi : Inner D u b.val) (I : Finset ℤ) (hI : (I.card:ℝ) ≤ D^2) :
      |(I.card:ℝ)*Reference.slope b| ≤ 256*u*D := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply (mul_le_mul hI hi.slope (abs_nonneg _) (by positivity)).trans
    exact le_of_eq (by field_simp)
  rcases le_total 0 k with hl|hl
  · let I := Finset.Ioc 0 k
    have hI : (I.card:ℝ) ≤ D^2 := by
      simp only [I,Int.card_Ioc,sub_zero]
      have hs : (k.toNat:ℝ) = (k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hl
      rw [hs]
      exact (le_abs_self _).trans hk
    have hp := (first_crossing β γ u (I := fun _ => I) monotone_const).pull
      (measurePreserving_fst (ν := field))
    apply hp.imp
    intro w hw
    have hn := hw 0
    simp only [crossing,mem_ofPred_eq,not_le] at hn
    change (γ.val-β.val)*((∑ i ∈ I, w.1 i)-I.card*Reference.slope γ) < u at hn
    rw [hc,show (∑ i ∈ I, w.1 i) = walk k w.1 by simpa [I] using
      (Response.walk_sub hl w.1).symm] at hn
    field_simp at hn
    change walk k w.1+0 ≤ _
    linarith only [hn,(abs_le.mp (h γ h₃ I hI)).2]
  let I := Finset.Ioc k 0
  have hI : (I.card:ℝ) ≤ D^2 := by
    simp only [I,Int.card_Ioc,zero_sub]
    have hs : (((-k).toNat:ℕ):ℝ) = -(k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr hl)
    rw [hs]
    exact (neg_le_abs _).trans hk
  have hp := (first_crossing β α u (I := fun _ => I) monotone_const).pull
    (measurePreserving_fst (ν := field))
  apply hp.imp
  intro w hw
  have hn := hw 0
  simp only [crossing,mem_ofPred_eq,not_le] at hn
  change (α.val-β.val)*((∑ i ∈ I, w.1 i)-I.card*Reference.slope α) < u at hn
  rw [show α.val-β.val = -(1/(8*D)) by linarith,
    show (∑ i ∈ I, w.1 i) = -walk k w.1 by simpa [I] using
      (Response.walk_sub hl w.1).symm] at hn
  field_simp at hn
  change walk k w.1+0 ≤ _
  linarith only [hn,(abs_le.mp (h α h₁ I hI)).1]

end
end KPZ.ReferenceCompact
