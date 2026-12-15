module

public import KPZ.Response.MeetingPanels
public import KPZ.Response.Diameter

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Meeting

open Exposure

variable {n : ℕ} {t N : ℝ≥0} {D A E z d q c : ℝ}

def pair (N t : ℝ≥0) (n : ℕ) (A D E : ℝ) : Set Timeline :=
  {ξ | Branches (N/3) N A ξ ∧ Scores (N/3) N A E ξ ∧ Scores (N/3+n*t) N A E ξ ∧
    ∀ i ∈ panels n, Close (dates N t n i.castSucc) N A (D/2) ξ}

def witnesses (N t : ℝ≥0) (n : ℕ) (D z E : ℝ) : Set (Sequence (n+1)) :=
  ⋃ x ∈ reach N, {r | ∃ w, r ∈ choice 0 x w ∧
    Avoids x w (panels n) (sites D x w) z (speed*t) (z*(2*E)) r}

theorem pair_exposes (h : StrictMono (dates N t n)) (hz : 0 < z) :
    ∀ᵐ ξ ∂process, ξ ∈ pair N t n A D E →
      ∀ᶠ B : Box in atTop, pieces (dates N t n) B ξ ∈ witnesses N t n D z E := by
  have ha := date_start N t n
  have hb := date_end N t n
  filter_upwards [pieces_joined h ha hb,sites_eligible (A := A) h ha hb,
    cut_consistent (↑(N/3:ℝ≥0)) N,cut_depth (↑(N/3:ℝ≥0)) N,cut_depth (↑(N/3+n*t:ℝ≥0)) N]
    with ξ hj hs hc hd hd'
  rintro ⟨⟨x,y,w,v,hx,hy,hw,hv,hn⟩,h₁,h₂,h₃⟩
  filter_upwards [selected_stable hc (hd x) hw,selected_stable hc (hd y) hv] with B hb₁ hb₂
  obtain ⟨W,hW⟩ := choice_exists 0 x (pieces (dates N t n) B ξ)
  obtain ⟨U,hU⟩ := choice_exists 0 y (pieces (dates N t n) B ξ)
  rw [← hj B] at hb₁ hb₂
  obtain ⟨hs₁,he₁⟩ := hb₁ _ hW.2
  obtain ⟨hs₂,he₂⟩ := hb₂ _ hU.2
  have hx' := hs _ _ _ hx hW.1 hs₁
  have hy' := hs _ _ _ hy hU.1 hs₂
  apply Set.mem_iUnion₂.mpr
  refine ⟨x,(h₁ x hx).1,W,hW,site y U,U,?_,required_score hz h₁ h₂ hd' hy hU.1 hs₂ hy'⟩
  intro i hi
  exact ⟨near_sites (h₃ i hi _ _ (hx' i) (hy' i)),hU.1 i,
    separate hW hU (by rwa [he₁,he₂]) i⟩

theorem witness_bound (B : Box) (h : StrictMono (dates N t n)) (hf : Fresh d q c t)
    (hd : 0 < d) (hq : 0 < q) (ht : 0 < t) (hN : 1 ≤ N) (E : ℝ) :
    process.real {ξ | pieces (dates N t n) B ξ ∈
      witnesses N t n (d*spatialWidth t) (q/beta t) E} ≤
        21*N*exp (q/beta t*(2*E) - n*c) := by
  let P := witnesses N t n (d*spatialWidth t) (q/beta t) E
  change process.real (pieces (dates N t n) B ⁻¹' P) ≤ _
  rw [(pieces_law h B).measureReal_preimage (Set.to_countable P).measurableSet.nullMeasurableSet]
  unfold P witnesses
  apply (measureReal_biUnion_finset_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (reach_card hN) (exp_pos _).le)
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro x _
  have he := hf.avoidance hq B (spans (dates N t n)) 0 x (panels n) (span_eq N t)
    (sites (d*spatialWidth t) x) (fun w i _ => narrow_sites (mul_pos hd (spatialWidth_pos ht)).le
      x w i) (q/beta t*(2*E))
  rw [panels_card] at he
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (exp_pos _).le)

theorem pair_bound (h : (n:ℝ≥0)*t = N/3) (hf : Fresh d q c t)
    (hd : 0 < d) (hq : 0 < q) (ht : 0 < t) (hN : 1 ≤ N) (A E : ℝ) :
    process.real (pair N t n A (d*spatialWidth t) E) ≤
      21*N*exp (q/beta t*(2*E) - n*c) := by
  have hv := dates_mono h ht (zero_lt_one.trans_le hN)
  exact eventual_bound (V := fun B => {ξ | pieces (dates N t n) B ξ ∈
    witnesses N t n (d*spatialWidth t) (q/beta t) E})
    (Eventually.of_forall fun B => witness_bound B hv hf hd hq ht hN E)
    (pair_exposes hv (div_pos hq (beta_pos _)))

theorem nearMeeting_bound {a : ℝ≥0} {p r : ℝ}
    (ha : a ≤ N/3) (hA : 0 ≤ A) (h : (n:ℝ≥0)*t = N/3) (hf : Fresh d q c t)
    (hd : 0 < d) (hq : 0 < q) (ht : 0 < t) (hN : 1 ≤ N) (hD : D ≤ d*spatialWidth t/2)
    (hs : ∀ b : ℝ≥0, (b:ℝ) ≤ 2*N/3 → process.real {ξ | ¬Scores b N A E ξ} ≤ p)
    (hr : ∀ b : ℝ≥0, (N:ℝ)/3 ≤ b → (b:ℝ) ≤ 2*N/3 →
      process.real {ξ | ¬Close b N A D ξ} ≤ r) :
    process.real {ξ | ¬NearMeeting a N A ξ} ≤
      n*r + 2*p + 21*N*exp (q/beta t*(2*E) - n*c) := by
  let fail := fun i : Fin (n+1) => {ξ | ¬Close (dates N t n i.castSucc) N A D ξ}
  have h₀ : process.real (⋃ i ∈ panels n, fail i) ≤ n*r := by
    apply (measureReal_biUnion_finset_le _ _).trans
    apply (Finset.sum_le_sum (fun i _ => hr _ (interior h i).1 (interior h i).2)).trans
    rw [Finset.sum_const,panels_card,nsmul_eq_mul]
  have h₁ : (↑(N/3:ℝ≥0):ℝ) ≤ 2*N/3 := by push_cast; linarith [N.coe_nonneg]
  have h₂ : (↑(N/3+n*t:ℝ≥0):ℝ) ≤ 2*N/3 := by rw [h]; push_cast; linarith
  have h₃ := pair_bound h hf hd hq ht hN A E
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn : N/3 < N := NNReal.coe_lt_coe.mp (by push_cast; linarith)
  rw [two_mul]
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add h₀
      ((measureReal_union_le _ _).trans (add_le_add (hs _ h₁) (hs _ h₂))))) h₃))
  apply ENNReal.toReal_mono (measure_ne_top process _)
  apply measure_mono_ae
  filter_upwards [branches ha hn hA] with ξ hb hξ
  by_cases he : ξ ∈ (⋃ i ∈ panels n, fail i) ∪
      ({ξ | ¬Scores (N/3) N A E ξ} ∪ {ξ | ¬Scores (N/3+n*t) N A E ξ})
  · exact Or.inl he
  simp only [Set.mem_union,Set.mem_iUnion,Set.mem_ofPred_eq,fail,not_or,
    not_exists,not_not] at he
  exact Or.inr ⟨hb hξ,he.2.1,he.2.2,fun i hi x y hx hy =>
    (he.1 i hi x y hx hy).trans hD⟩

end Meeting

end Response

end
end KPZ
