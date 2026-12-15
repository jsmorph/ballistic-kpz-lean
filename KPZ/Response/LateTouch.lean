module

public import KPZ.Response.LateAvoidance

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Late

open Exposure Meeting

variable {n : ℕ} {a N t : ℝ≥0} {A D E z : ℝ}

/-- The exposure argument for an arbitrary near path. -/
theorem touches (ha : 0 < a) (ht : 0 < t) (hN : a+n*t < N) (hz : 0 < z) (hA : 0 ≤ A) :
    ∀ᵐ ξ ∂process, Scores a N A E ξ → Scores (a+n*t) N A E ξ →
      (∀ i ∈ core n, Close (times a N t n i.castSucc) N A (D/2) ξ) →
      ∀ᶠ B in atTop, pieces (times a N t n) B ξ ∉ missed t n D z A E →
        Touches a (a+n*t) N A ξ B := by
  have hv := strict ha ht hN
  have h₀ := start a N t n
  have h₁ := finish a N t n
  have ha' := (le_add_of_nonneg_right (by positivity : 0 ≤ n*t)).trans hN.le
  filter_upwards [cut_depth 0 N,cut_consistent 0 N,pieces_joined hv h₀ h₁,
    center_pieces hv,positions (A := A) hv h₀ h₁,score_floor (A := A) ha' t n E]
    with ξ hd hc hj hm hp hs hL hR he
  obtain ⟨x,hx⟩ := lastEnd_exists (hd 0)
  filter_upwards [selected_stable hc (hd 0) hx] with B hb h p u v w f g hq h₁ h₂ hw h₃ h₄ hH
  let R := pieces (times a N t n) B ξ
  have hJ : joined R = ξ (0,N) B := hj B
  have hM : joined (center R) = ξ (a,↑(a+n*t)) B := hm B
  have hF : R 0 = ξ (0,a) B := front _ _ _ _ _ _
  obtain ⟨W,hW⟩ := choice_exists 0 0 R
  have hq' := hW.2
  rw [hJ] at hq'
  have hqe := hq'.unique hq
  have hqH : High N A ξ (joined W) := by
    rw [High,(hb _ hq').1]
    exact le_add_of_nonneg_right hA
  rw [← hJ] at hw
  obtain ⟨U,hU,hu⟩ := path_follows hw
  rw [← hu] at hH
  have hpos := hp B _ hW.1 hqH
  have hpos' := hp B _ hU hH
  have hi := hits hz hW hU (hs hL hR B _ hU hH hpos')
    (fun i hi => he i hi _ _ (hpos _) (hpos' _)) h
  rw [← hF] at h₁ h₃
  rw [← hM] at h₂ h₄
  obtain ⟨hw₁,hw₂,_⟩ := identify hW.1 hqe h₁ h₂
  obtain ⟨hu₁,hu₂,_⟩ := identify hU hu h₃ h₄
  unfold Hits at hi
  rwa [hw₁,hw₂,hu₁,hu₂,hM] at hi

def exception (a N t : ℝ≥0) (n : ℕ) (A E R D z : ℝ) (B : Box) : Set Timeline :=
  (⋃ i ∈ core n, {ξ | ¬Close (times a N t n i.castSucc) N A R ξ}) ∪
    ({ξ | ¬Scores a N A E ξ} ∪ {ξ | ¬Scores (a+n*t) N A E ξ}) ∪
    {ξ | pieces (times a N t n) B ξ ∈ missed t n D z A E}

variable {R p r d q c : ℝ}

theorem failure (ha : 0 < a) (ht : 0 < t) (hN : a+n*t < N) (hz : 0 < z)
    (hA : 0 ≤ A) (hR : R ≤ D/2) :
    ∀ᵐ ξ ∂process, ∀ᶠ B in atTop, ¬Touches a (a+n*t) N A ξ B →
      ξ ∈ exception a N t n A E R D z B := by
  filter_upwards [touches (E := E) (D := D) ha ht hN hz hA] with ξ h
  by_cases he : ξ ∈ (⋃ i ∈ core n, {ξ | ¬Close (times a N t n i.castSucc) N A R ξ}) ∪
      ({ξ | ¬Scores a N A E ξ} ∪ {ξ | ¬Scores (a+n*t) N A E ξ})
  · exact Eventually.of_forall fun _ _ => .inl he
  simp only [Set.mem_union,Set.mem_iUnion,Set.mem_ofPred_eq,not_or,not_exists,not_not] at he
  filter_upwards [h he.2.1 he.2.2 (fun i hi x y hx hy =>
    (he.1 i hi x y hx hy).trans hR)] with B hB hf
  exact .inr (by_contra fun hn => hf (hB hn))

theorem exception_bound (ha : 0 < a) (ht : 0 < t) (hN : a+n*t < N)
    (hm : (N:ℝ)/3 ≤ a) (hb : (↑(a+n*t:ℝ≥0):ℝ) ≤ 2*N/3)
    (hf : Fresh d q c t) (hd : 0 < d) (hq : 0 < q)
    (hs : ∀ b : ℝ≥0, (b:ℝ) ≤ 2*N/3 → process.real {ξ | ¬Scores b N A E ξ} ≤ p)
    (hr : ∀ b : ℝ≥0, (N:ℝ)/3 ≤ b → (b:ℝ) ≤ 2*N/3 →
      process.real {ξ | ¬Close b N A R ξ} ≤ r) (B : Box) :
    process.real (exception a N t n A E R (d*spatialWidth t) (q/beta t) B) ≤
      n*r + 2*p + exp (q/beta t*(2*E+A) - n*c) := by
  have hv := strict ha ht hN
  have hah : (a:ℝ) ≤ 2*N/3 :=
    (NNReal.coe_le_coe.mpr (le_add_of_nonneg_right (by positivity : 0 ≤ n*t))).trans hb
  rw [two_mul]
  refine (measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add ?_
      ((measureReal_union_le _ _).trans (add_le_add (hs _ hah) (hs _ hb)))))
    (missed_bound B hv hf hd hq ht _ _))
  apply (measureReal_biUnion_finset_le _ _).trans
  rw [show (n:ℝ)*r = ∑ _ ∈ core n, r by rw [Finset.sum_const,nsmul_eq_mul,core_card]]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  change process.real {ξ | ¬Close (times a N t n j.succ.castSucc) N A R ξ} ≤ r
  rw [middle]
  apply hr
  · exact hm.trans (NNReal.coe_le_coe.mpr (le_add_of_nonneg_right (by positivity)))
  · exact (NNReal.coe_le_coe.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Fin.le_last j)) (by positivity)))).trans hb

end Late

end Response

end
end KPZ
