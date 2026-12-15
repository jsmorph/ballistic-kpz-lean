module

public import KPZ.Sharp.Output.Group

@[expose] public section

namespace KPZ.Sharp.Output

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower

variable {c : Setup} {F : Inputs → ℝ} {E : Inputs → Prop}

theorem regular_later (h : Regular c.Λ F) (i : ℤ) : Regular c.Λ (fun ω => F (later c i ω)) :=
  ⟨h.meas.comp (later_law _ _).measurable,(later_law c i).integrable_comp_of_integrable h.int⟩

theorem regular_bit_mul {Λ : ℕ} (he : Measurable E) (h : Regular Λ F) :
    Regular Λ (fun ω => bit (E ω) * F ω) := by
  have ee : (fun ω => bit (E ω) * F ω) = {ω | E ω}.indicator F := by
    funext ω
    by_cases hw : E ω <;> simp [Panels.bit,hw]
  rw [ee]
  have hm := measurableSet_setOfPred.mpr he
  exact ⟨h.meas.indicator hm,h.int.indicator hm⟩

namespace Groups

variable (r : Groups c)

theorem incoming (ω : Inputs) :
    (∑ n ∈ Finset.range (width-1), bit (r.start (later c (-↑(n+1:ℕ)) ω))) +
        bit (r.active ω) = 1 := by
  by_cases h : r.active ω
  · rw [bit_true h,Finset.sum_eq_zero,zero_add]
    intro n hn
    rw [Finset.mem_range] at hn
    exact bit_false (h _ (by omega) (by omega))
  rw [bit_false h,add_zero]
  unfold active at h
  push Not at h
  obtain ⟨n,hn,hn',hs⟩ := h
  rw [Finset.sum_eq_single_of_mem (n-1) (Finset.mem_range.mpr (by omega))]
  · rw [show n-1+1 = n by omega,bit_true hs]
  intro m hm hne
  rw [Finset.mem_range] at hm
  apply bit_false
  intro he
  rcases lt_trichotomy (m+1) n with hl|hl|hl
  · have := r.separate _ _ _ hs he (by omega)
    omega
  · omega
  have := r.separate _ _ _ he hs (by omega)
  omega

def part (F : Inputs → ℝ) (ω : Inputs) :=
  (∑ n ∈ Finset.range (width-1), bit (r.start ω)*F (later c (n+1:ℕ) ω)) +
      bit (r.active ω)*F ω

theorem part_eq (F : Inputs → ℝ) (ω : Inputs) :
    r.part F ω = bit (r.active ω) * ∑ n ∈ Finset.range (r.size ω), F (later c n ω) := by
  by_cases h : r.start ω
  · have ha : r.active ω := by simpa using r.starts_active (i := 0) (ω := ω) (by simpa using h)
    have he : width = width-1+1 := by decide
    simp only [part,size,ite_eq_left h,bit_true h,bit_true ha,one_mul]
    conv_rhs => rw [he,Finset.sum_range_succ']
    simp only [Nat.cast_zero,later_zero]
  simp [part,size,h,Panels.bit]

theorem part_mean (h : Regular c.Λ F) :
    (∫ ω, r.part F ω ∂inputs c.Λ) = ∫ ω, F ω ∂inputs c.Λ := by
  let L (n : ℕ) (ω : Inputs) := bit (r.start ω)*F (later c (n+1:ℕ) ω)
  let R (n : ℕ) (ω : Inputs) := bit (r.start (later c (-↑(n+1:ℕ)) ω))*F ω
  let G (ω : Inputs) := bit (r.active ω)*F ω
  let S := Finset.range (width-1)
  have hl (n : ℕ) : Regular c.Λ (L n) := regular_bit_mul r.meas (regular_later h _)
  have hr (n : ℕ) : Regular c.Λ (R n) :=
    regular_bit_mul (r.meas.comp (later_law _ _).measurable) h
  have hg : Regular c.Λ G := regular_bit_mul r.measurable_active h
  have he (n : ℕ) : (∫ ω, L n ω ∂inputs c.Λ) = ∫ ω, R n ω ∂inputs c.Λ := by
    rw [← later_mean c (-↑(n+1:ℕ)) (hl n).meas]
    simp only [L,R,later_add,add_neg_cancel,later_zero]
  have hh : F = (fun ω => (∑ n ∈ S, R n ω)+G ω) := by
    funext ω
    unfold R S G
    rw [← Finset.sum_mul,← add_mul,r.incoming,one_mul]
  change (∫ ω, (∑ n ∈ S, L n ω)+G ω ∂inputs c.Λ) = _
  conv_rhs => rw [hh]
  rw [integral_add (integrable_finsetSum S fun n _ => (hl n).int) hg.int,
    integral_add (integrable_finsetSum S fun n _ => (hr n).int) hg.int,
    integral_finsetSum _ (fun n _ => (hl n).int),integral_finsetSum _ (fun n _ => (hr n).int)]
  simp only [he]

theorem integral_le_zero (h : Regular c.Λ F)
    (h₀ : ∀ᵐ ω ∂inputs c.Λ, r.active ω → ∑ n ∈ Finset.range (r.size ω), F (later c n ω) ≤ 0) :
    (∫ ω, F ω ∂inputs c.Λ) ≤ 0 := by
  rw [← r.part_mean h]
  apply integral_nonpos_of_ae
  filter_upwards [h₀] with ω hw
  rw [r.part_eq]
  by_cases ht : r.active ω
  · rw [bit_true ht,one_mul]
    exact hw ht
  rw [bit_false ht,zero_mul]
  exact le_rfl

end Groups

end
end KPZ.Sharp.Output
