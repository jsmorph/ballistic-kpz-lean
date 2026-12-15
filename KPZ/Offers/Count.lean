module

public import KPZ.Offers.Tracked

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

variable {J : Prizes} {τ E X : ℝ} {d : ℕ} {ξ : Timeline}

theorem place (hd : 0 < d) (x : ℤ) : (x - (x/(d:ℤ))*(d:ℤ)).natAbs ≤ d := by
  have h := mem_cell hd x
  rw [cell,Finset.mem_Ico] at h
  omega

theorem nearby (hd : 0 < d) {j : ℤ} (hx : (x - j*(d:ℤ)).natAbs ≤ 5*d) :
    j ∈ window (x/(d:ℤ)) 6 := by
  have hh := place hd x
  have hp : 0 < (d:ℤ) := by exact_mod_cast hd
  have h₁ : j ≤ (x/(d:ℤ)) + 6 := by
    apply Int.le_of_mul_le_mul_right _ hp
    rw [add_mul]
    omega
  have h₂ : (x/(d:ℤ)) - 6 ≤ j := by
    apply Int.le_of_mul_le_mul_right _ hp
    rw [sub_mul]
    omega
  rw [mem_window]
  omega

private theorem indicator_sum (G : Box) (F : ℤ → Set Timeline) (x : ℤ)
    (h : ∀ j, ξ ∈ F j → j ∈ window x 6) : ∑ j ∈ G, hit (F j) ξ ≤ 13 := by
  classical
  rw [← Finset.sum_subset (Finset.inter_subset_left (s₂ := window x 6)) (by
    intro i hi hg
    exact Set.indicator_of_notMem (fun hm => hg (Finset.mem_inter.mpr ⟨hi,h i hm⟩)) _)]
  apply (Finset.sum_le_card_nsmul _ _ 1 fun j _ => (hit_bounds (F j) ξ).2).trans
  have hc := Finset.card_le_card (Finset.inter_subset_right (s₁ := G) (s₂ := window x 6))
  rw [window_card] at hc
  rw [nsmul_eq_mul,mul_one]
  exact_mod_cast hc

theorem count (G : Box) (hd : 0 < d) {F : Set Timeline} (hF : MeasurableSet F)
    (hf : ∀ᵐ ξ ∂process, ξ ∉ F → ∃ x, Tracked J a S N 0 E d x ξ) :
    (∑ j ∈ G, process.real (Busy J a S N E d (j*(d:ℤ)))) ≤
      13 + (G.card:ℝ)*process.real F := by
  let V (j : ℤ) := Busy J a S N E d (j*(d:ℤ))
  have hv (j : ℤ) : MeasurableSet (V j) := busy_measurable _ _ _ _ _ _ _
  have hi (j : ℤ) : Integrable (hit (V j)) process := (integrable_const (1:ℝ)).indicator (hv _)
  have hi' : Integrable (hit F) process := (integrable_const (1:ℝ)).indicator hF
  have h : (∫ ξ, ∑ j ∈ G, hit (V j) ξ ∂process) ≤
      ∫ ξ, 13 + (G.card:ℝ)*hit F ξ ∂process := by
    apply integral_mono_ae (integrable_finsetSum G (fun i _ => hi i))
      ((integrable_const _).add (hi'.const_mul _))
    filter_upwards [hf] with ξ hξ
    change (∑ j ∈ G, hit (V j) ξ) ≤ 13 + (G.card:ℝ)*hit F ξ
    by_cases he : ξ ∈ F
    · simp only [hit,Set.indicator_of_mem he,Pi.one_apply,mul_one]
      apply (Finset.sum_le_card_nsmul _ _ (1:ℝ) fun j _ => (hit_bounds (V j) ξ).2).trans
      rw [nsmul_eq_mul,mul_one]
      exact le_add_of_nonneg_left (by norm_num)
    · obtain ⟨x,hx⟩ := hξ he
      simp only [hit,Set.indicator_of_notMem he,mul_zero,add_zero]
      apply indicator_sum G V (x/(d:ℤ))
      intro j hj
      exact nearby hd (le_of_not_gt (fun hg => hj ⟨x,hg,hx⟩))
  rw [integral_finsetSum G (fun i _ => hi i),integral_add (integrable_const _)
    (hi'.const_mul _),integral_const,integral_const_mul,hit_mean hF] at h
  simpa only [hit_mean (hv _),probReal_univ,smul_eq_mul,one_mul,V] using h

theorem Tracked.mono (h : Tracked J a S N A E d x ξ) (hA : A ≤ M) :
    Tracked J a S N M E d x ξ := by
  obtain ⟨i,hi,u,w,v,hu,hx,hw,hv,hs,hr⟩ := h
  exact ⟨i,hi,u,w,v,hu,hx,hw,hv,hs.trans (add_le_add_right hA _),hr⟩

def Ready (J : Prizes) (a S N : ℝ≥0) (A E : ℝ) (d : ℕ) (G : Box) (ξ : Timeline) : Prop :=
  (∃ x, Tracked J a S N 0 E d x ξ ∧ x/(d:ℤ) ∈ G) ∧
  ∀ x, Encounter.Eligible J a N A x ξ → Tracked J a S N A E d x ξ ∧ x/(d:ℤ) ∈ G

def Failure (J : Prizes) (a N : ℝ≥0) (τ A : ℝ) (d : ℕ) : Set Timeline :=
  {ξ | τ ≤ J.free (ξ (0,N)) ∧
    (J.free (ξ (0,N)) ≤ τ + A ∨ ξ ∈ Encounter.spread J a N A (7*d))}

theorem Ready.fails {G : Box} (h : Ready J a S N A E d G ξ) (hd : 0 < d) (hA : 0 ≤ A)
    (hv : ξ ∈ Failure J a N τ A d) :
    ξ ∈ ⋃ j ∈ G, Rare J a S N τ A E d (j*(d:ℤ)) := by
  rcases hv with ⟨ht,hv|⟨x,y,hx,hy,hxy⟩⟩
  · obtain ⟨x,hu,hg⟩ := h.1
    exact Set.mem_biUnion hg ⟨ht,⟨x,place hd x,hu.mono hA⟩,Or.inl hv⟩
  obtain ⟨hu,hg⟩ := h.2 x hx
  have he := place hd x
  exact Set.mem_biUnion hg ⟨ht,⟨x,he,hu⟩,Or.inr ⟨y,by omega,(h.2 y hy).1⟩⟩

theorem aggregate (J : Prizes) (τ : ℝ) (h : Panels t n (2*d) m C p X)
    (ha : 0 < a) (hN : a+S ≤ N) (hS : S = n*t) (hA : 0 ≤ A) (hA' : A ≤ beta t/2)
    (hd : 0 < d) {G : Box} {F : Set Timeline} (hF : MeasurableSet F)
    (hf : ∀ᵐ ξ ∂process, ξ ∉ F → Ready J a S N A (n*beta t) d G ξ) :
    process.real (Failure J a N τ A d) ≤ process.real F + ((G.card:ℝ)*loss t n (2*d) m C p X +
      4/(p*X) * (13 + (G.card:ℝ)*process.real F)) := by
  have hp := h.prob
  have hX := h.scale
  have hc := count G hd hF (J := J) (a := a) (S := S) (N := N) (E := n*beta t) <|
    hf.mono fun _ hξ he => (hξ he).1.imp fun _ hx => hx.1
  have hU : Failure J a N τ A d ≤ᵐ[process]
      F ∪ ⋃ j ∈ G, Rare J a S N τ A (n*beta t) d (j*(d:ℤ)) := by
    filter_upwards [hf] with ξ hξ ht
    exact or_iff_not_imp_left.mpr fun he => (hξ he).fails hd hA ht
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hU)).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add le_rfl
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_sum fun j _ => rare J τ h ha hN hS hA' (j*(d:ℤ))).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by positivity))

end
end KPZ.Offers
