module

public import KPZ.Fields.PanelError

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

variable {m : ℕ} {t : ℝ≥0} {x y z j : ℤ} {ω : Slice} {ε E C D p u q : ℝ}

theorem MongeOn.lower {Q : ℤ → ℤ → ℝ} {U : Finset ℤ}
    (h : MongeOn Q U) (hs : cell m j ⊆ U) (hb : SmallOn Q (cell m j) E)
    (hx : x ∈ cell m j) (hy : y ∈ U) :
    ∃ a ∈ corners m j, Q a y ≤ Q x y + 2*E := by
  let l := j*(m : ℤ)
  let r := j*(m : ℤ) + m - 1
  have hl : l ∈ corners m j := Finset.mem_insert_self _ _
  have hr : r ∈ corners m j := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h₀ := Finset.mem_Ico.mp hx
  have hm : 0 < m := by omega
  have h₁ := abs_le.mp (hb _ hx _ hx)
  rcases le_total x y with hxy|hyx
  · have hR := corners_subset hm j hr
    have h₂ := abs_le.mp (hb _ hR _ hx)
    have h₃ := h _ (hs hx) _ (hs hR) _ (hs hx) _ hy (by unfold r; omega) hxy
    exact ⟨r,hr,by linarith only [h₁,h₂,h₃]⟩
  · have hL := corners_subset hm j hl
    have h₂ := abs_le.mp (hb _ hL _ hx)
    have h₃ := h _ (hs hL) _ (hs hx) _ hy _ (hs hx) h₀.1 hyx
    exact ⟨l,hl,by linarith only [h₁,h₂,h₃]⟩

def RoundedLower (t : ℝ≥0) (z : ℤ) (ε E q : ℝ) : Prop :=
  ∃ a : ℤ, |(a : ℝ)| ≤ t/2 ∧ |a-z| ≤ (cellSize t : ℤ) ∧ (1-2*ε)*B t a ≤ q+E

def PanelLower (t : ℝ≥0) (ε E : ℝ) (ω : Slice) : Prop :=
  ∀ z : ℤ, |(z : ℝ)| ≤ t/4 →
    RoundedLower t z ε E (Q0 t 0 z ω) ∧ RoundedLower t z ε E (Q0 t z 0 ω)

private theorem rounded_lower_measurable {f : Slice → ℝ} (hf : Measurable f) :
    MeasurableSet {ω | RoundedLower t z ε E (f ω)} := by
  simp only [RoundedLower,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun _ => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter (measurableSet_le measurable_const (hf.add measurable_const)))

theorem panel_lower_measurable (t : ℝ≥0) (ε E : ℝ) :
    MeasurableSet {ω | PanelLower t ε E ω} := by
  simp only [PanelLower,Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (rounded_lower_measurable (measurable_Q0 _ _ _)).inter
      (rounded_lower_measurable (measurable_Q0 _ _ _))

private theorem panel_cell_near (hw : spatialWidth t ≤ t/4) (hz : |(z : ℝ)| ≤ t/4)
    (hj : z ∈ cell (cellSize t) j) {a : ℤ} (ha : a ∈ cell (cellSize t) j) :
    |(a : ℝ)| ≤ t/2 ∧ |a-z| ≤ (cellSize t : ℤ) := by
  have h₁ := in_cell_close ha hj
  refine ⟨by linarith [abs_sub_abs_le_abs_sub (a : ℝ) z],?_⟩
  simp only [cell,Finset.mem_Ico] at ha hj
  rw [abs_le]
  omega

private theorem panel_monge (ht : 0 < t) (hc : Consistent ω) (hd : ∀ x, FiniteDepth ω x)
    (hw : spatialWidth t ≤ t/4) (hz : |(z : ℝ)| ≤ t/4)
    (hj : z ∈ cell (cellSize t) j)
    (hg : ConeAccurate t 2 0.99 ((t : ℝ)^(3/4 : ℝ)) ω) :
    MongeOn (fun a b => Q0 t a b ω) (insert 0 (cell (cellSize t) j)) := by
  apply Q0_monge_on hc hd
  intro a ha b hb
  have hp := NNReal.coe_pos.mpr ht
  have h₁ (c : ℤ) (hc : c ∈ insert 0 (cell (cellSize t) j)) :
      |(c : ℝ)| ≤ t/2 ∧ |(c : ℝ)-z| ≤ t/4 := by
    rcases Finset.mem_insert.mp hc with rfl|h'
    · exact ⟨by simp; positivity,by simpa using hz⟩
    exact ⟨(panel_cell_near hw hz hj h').1,(in_cell_close h' hj).trans hw⟩
  have h₂ : |((b : ℝ)-a)/t| ≤ 0.99 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith [(h₁ a ha).2,(h₁ b hb).2,abs_sub_le (b : ℝ) z a,abs_sub_comm (a : ℝ) z]
  exact (AccuratePair.iff.mp (hg a b (by linarith [(h₁ a ha).1]) h₂)).1

private theorem panel_round (ht : 0 < t) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hw : spatialWidth t ≤ t/4) (hz : |(z : ℝ)| ≤ t/4)
    (hj : z ∈ cell (cellSize t) j) {e : ℝ} (he : 0 ≤ e)
    (her : ∀ a ∈ cell (cellSize t) j, |(a : ℝ)| ≤ t/2 → 3 * e / ε ≤ ε*B t a + E)
    {Q : ℤ → ℤ → ℝ} (h : MongeOn Q (insert 0 (cell (cellSize t) j)))
    (hb : SmallOn Q (cell (cellSize t) j) e)
    (hl : ∀ a ∈ corners (cellSize t) j, |(a : ℝ)| ≤ t/2 →
      |Q a 0 - B t a| ≤ ε*B t a + e/ε) :
    RoundedLower t z ε E (Q z 0) := by
  obtain ⟨a,ha,hq⟩ := h.lower (Finset.subset_insert _ _) hb hj (Finset.mem_insert_self _ _)
  have hA := corners_subset (cellSize_pos ht) _ ha
  obtain ⟨h₁,h₂⟩ := panel_cell_near hw hz hj hA
  refine ⟨a,h₁,h₂,?_⟩
  have hh := her _ hA h₁
  rw [mul_div_assoc] at hh
  have h₃ : e ≤ e/ε := le_div_self he hε hε'
  linarith only [h₃,hh,hq,(abs_le.mp (hl _ ha h₁)).1]

private theorem panel_lower_of_cells (ht : 0 < t) (hc : Consistent ω)
    (hd : ∀ x, FiniteDepth ω x) (hw : spatialWidth t ≤ t/4)
    (hg : ConeAccurate t 2 0.99 ((t : ℝ)^(3/4 : ℝ)) ω)
    (hC : 0 < C) (hε : 0 < ε) (hε' : ε ≤ 1) (hu : 1 ≤ u)
    (her : ∀ j a : ℤ, a ∈ cell (cellSize t) j → |(a : ℝ)| ≤ t/2 →
      3 * (C * beta t * (cellParameter u j)^p) / ε ≤ ε*B t a + E)
    (h : PanelCells t ε C p u ω) : PanelLower t ε E ω := by
  intro z hz
  obtain ⟨j,hj⟩ : ∃ j, z ∈ cell (cellSize t) j := ⟨_,mem_cell (cellSize_pos ht) _⟩
  have hp := NNReal.coe_pos.mpr ht
  obtain ⟨hs,hb⟩ := h j (startCells_mem ht hj (by linarith))
  have hh := panel_monge ht hc hd hw hz hj hg
  have hu' := (zero_lt_one.trans_le hu).trans_le (cellParameter_ge u j)
  have he := mul_nonneg (mul_pos hC (beta_pos t)).le (rpow_pos_of_pos hu' p).le
  refine ⟨panel_round ht hε hε' hw hz hj he (her j) hh.transpose hs.transpose ?_,
    panel_round ht hε hε' hw hz hj he (her j) hh hs ?_⟩
  · exact fun _ ha h₁ => (hb _ ha h₁).1
  · exact fun _ ha h₁ => (hb _ ha h₁).2

theorem panel_lower (hw : WindowTail) (hc : CenteredTail) :
    ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        (clocks t).real {ω | ¬PanelLower t ε (C*beta t*u^p/ε^3) ω} ≤ C*exp (-u) := by
  obtain ⟨C,p,d,hC,hp,hd,h⟩ := panel_cells hw hc
  obtain ⟨D,hD,he⟩ := panel_error hC hp
  let A := max D (panelFactor C + 30)
  have hA : 0 < A := lt_max_of_lt_left hD
  have hg := cone_accuracy (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0.99 : ℝ) < 1)
    zero_lt_one (by norm_num : (1/8 : ℝ)+1/2 < 3/4) (by norm_num)
  refine ⟨A,2*p,min d (1/8),hA,by positivity,by positivity,?_⟩
  filter_upwards [h,he,hg,eventually_ge_atTop 1,hw.angle_small 1 (by norm_num : (0:ℝ) < 1/4)]
    with t h he hg ht ha u hu hu' ε hε hε'
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht₀ := zero_lt_one.trans_le ht
  have hu₁ := hu'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_left _ _))
  have hu₂ := hu'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_right _ _))
  have hW : spatialWidth t ≤ t/4 := by
    rw [one_mul] at ha
    unfold spatialWidth
    linarith only [mul_le_mul_of_nonneg_left ha t.coe_nonneg]
  apply le_trans _ ((measureReal_union_le _ _).trans
    ((add_le_add (h _ hu hu₁ _ hε hε') (hg _ hu hu₂)).trans ?_))
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [clocks_consistent t,finite_depth t] with ω hc hd
    intro hn
    by_contra hh
    have h₁ : PanelCells t ε C p u ω := by_contra fun e => hh (.inl e)
    have h₂ : ConeAccurate t 2 0.99 (1*(t : ℝ)^(3/4 : ℝ)) ω := by_contra fun e => hh (.inr e)
    rw [one_mul] at h₂
    apply hn
    apply panel_lower_of_cells ht₀ hc hd hW h₂ hC hε hε' hu _ h₁
    intro j a ha hz
    have hb := beta_pos t
    have hu₀ := zero_lt_one.trans_le hu
    exact (he j a ha hz u ε hu hε hε').trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le) (by positivity)) (by positivity)))
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      ((le_of_eq (show panelFactor C + 6*(2*2+1) = panelFactor C + 30 by ring)).trans
        (le_max_right _ _)) (exp_pos _).le

end
end KPZ.Fields
