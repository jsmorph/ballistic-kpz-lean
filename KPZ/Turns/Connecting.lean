module

public import KPZ.Turns.Experiment

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

variable {n h : ℕ} {a : ℝ} {ω : Sample} {q : Pair}

def costGap (h : ℕ) (a : ℝ) (x y : ℤ) (ξ : Slice) := max (Q0 h x y ξ) 0 / a

def terminal (n h : ℕ) (a : ℝ) (ω : Sample) := Q0 (total n h) 0 0 (assemble ω) / a

def terminalPos (n h : ℕ) (a : ℝ) (ω : Sample) := positive (total n h) (assemble ω) / a

theorem costGap_nn (ha : 0 < a) (h : ℕ) (x y : ℤ) (ξ : Slice) :
    0 ≤ costGap h a x y ξ := div_nonneg (le_max_right _ _) ha.le

theorem costGap_leg (ha : 0 < a) (hh : M*a ≤ speed*h) {x y : ℤ} {ξ : Slice}
    (hs : costGap h a x y ξ < M) :
    ∃ (D : Box) (k : ℕ), Leg (ξ D) x y k ∧ speed*h-k ≤ costGap h a x y ξ*a := by
  have he : speed*h-score0 x y ξ ≤ costGap h a x y ξ*a := by
    rw [costGap,div_mul_cancel₀ _ ha.ne',Q0,NNReal.coe_natCast]
    exact le_max_left _ _
  cases hp : passageScore x y ξ using WithBot.recBotCoe with
  | bot =>
    rw [show score0 x y ξ=0 by simp [score0,hp]] at he
    linarith only [he,hh,mul_lt_mul_of_pos_right hs ha]
  | coe k =>
    obtain ⟨D,w,hw,hd,hk⟩ := score_has_path hp
    rw [score0_eq hp] at he
    exact ⟨D,k,⟨w,hw,hd,hk.ge⟩,he⟩

theorem assemble_score (hc : Clean ω)
    {A B C D E : Box} {x₀ x₁ x₂ x₃ : ℤ} {k₀ k₁ k₂ k₃ k₄ : ℕ}
    (h₀ : Leg (ω.2.1.1 A) 0 x₀ k₀) (h₁ : Leg (ω.1.1 B) x₀ x₁ k₁)
    (h₂ : Leg (ω.2.1.2 C) x₁ x₂ k₂) (h₃ : Leg (ω.1.2 D) x₂ x₃ k₃)
    (h₄ : Leg (ω.2.2 E) x₃ 0 k₄) :
    (k₀:ℝ)+k₁+k₂+k₃+k₄ ≤ score0 0 0 (assemble ω) := by
  let U := ((A ∪ B) ∪ (C ∪ D)) ∪ E
  obtain ⟨hB,hD,hA,hC,hE,hd⟩ := hc
  have hA' : A ⊆ U := by unfold U;grind
  have hB' : B ⊆ U := by unfold U;grind
  have hC' : C ⊆ U := by unfold U;grind
  have hD' : D ⊆ U := by unfold U;grind
  have hE' : E ⊆ U := Finset.subset_union_right
  have hl : Leg (assemble ω U) 0 0 (k₀+k₁+(k₂+k₃)+k₄) :=
    (((h₀.mono (hA.sublist hA')).append (h₁.mono (hB.sublist hB'))).append
      ((h₂.mono (hC.sublist hC')).append (h₃.mono (hD.sublist hD')))).append
      (h₄.mono (hE.sublist hE'))
  simpa only [Nat.cast_add,add_assoc] using score0_of_leg hd hl

namespace Strip

variable (R : Strip) (s : Bool)

def linkCosts (h : ℕ) (a : ℝ) (q : Pair) (ξ : Gaps) :=
  costGap h a 0 (R.x₀ s q) ξ.1.1 + costGap h a (R.x₁ s q) (R.x₂ s q) ξ.1.2 +
    costGap h a (R.x₃ s q) 0 ξ.2

def gapsTotal (h : ℕ) (a : ℝ) (ω : Sample) :=
  R.linkCosts s h a (R.runs s ω.1) ω.2

theorem gapsTotal_nn (ha : 0 < a) (h : ℕ) (ω : Sample) :
    0 ≤ R.gapsTotal s h a ω :=
  add_nonneg (add_nonneg (costGap_nn ha _ _ _ _) (costGap_nn ha _ _ _ _))
    (costGap_nn ha _ _ _ _)

theorem joined (ha : 0 < a) (hh : M*a ≤ speed*h) (hn : M*a ≤ speed*n)
    (hc : Clean ω) (he : q = R.runs s ω.1)
    (h₁ : -M < R.yieldAt n a M q.1) (h₂ : -M < R.yieldAt n a M q.2)
    (hc' : R.linkCosts s h a q ω.2 < M) :
    terminal n h a ω + R.result n a M q ≤ R.linkCosts s h a q ω.2 := by
  obtain ⟨hk₁,he₁⟩ := R.positive_rank ha hn h₁
  obtain ⟨hk₂,he₂⟩ := R.positive_rank ha hn h₂
  have h₀ := costGap_nn ha h 0 (R.x₀ s q) ω.2.1.1
  have h₃ := costGap_nn ha h (R.x₁ s q) (R.x₂ s q) ω.2.1.2
  have h₄ := costGap_nn ha h (R.x₃ s q) 0 ω.2.2
  unfold linkCosts at hc'
  obtain ⟨A,k₀,hA,hA'⟩ := costGap_leg ha hh
    (show costGap h a 0 (R.x₀ s q) ω.2.1.1 < M by linarith only [hc',h₃,h₄])
  obtain ⟨C,k₂,hC,hC'⟩ := costGap_leg ha hh
    (show costGap h a (R.x₁ s q) (R.x₂ s q) ω.2.1.2 < M by linarith only [hc',h₀,h₄])
  obtain ⟨E,k₄,hE,hE'⟩ := costGap_leg ha hh
    (show costGap h a (R.x₃ s q) 0 ω.2.2 < M by linarith only [hc',h₀,h₃])
  have hB : Leg (ω.1.1 (boxes (R.route false s) R.box)) (R.x₀ s q) (R.x₁ s q) (R.rank q.1) := by
    subst q
    exact R.realize false s _ (R.selected hk₁)
  have hD : Leg (ω.1.2 (boxes (R.route true s) R.box)) (R.x₂ s q) (R.x₃ s q) (R.rank q.2) := by
    subst q
    exact R.realize true s _ (R.selected hk₂)
  have hv := assemble_score hc hA hB hC hD hE
  apply le_of_mul_le_mul_left _ ha
  rw [terminal,mul_add,mul_div_cancel₀ _ ha.ne',Q0,total,NNReal.coe_natCast,result,linkCosts]
  push_cast
  linarith only [he₁,he₂,hA',hC',hE',hv]


def error (n h : ℕ) (a M : ℝ) (ω : Sample) :=
  R.gapsTotal s h a ω + (terminalPos n h a ω ^ 2 + R.alternativeSquares n a M s ω)/M

theorem error_nn (ha : 0 < a) (hM : 0 < M) (n h : ℕ) (ω : Sample) :
    0 ≤ R.error s n h a M ω :=
  add_nonneg (R.gapsTotal_nn s ha _ _) (div_nonneg (add_nonneg (sq_nonneg _)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))) hM.le)

theorem error_le (ha : 0 < a) (hM : 0 < M) (hh : M*a ≤ speed*h) (hn : M*a ≤ speed*n)
    (hc : Clean ω) :
    terminal n h a ω + R.alternative n a M s ω ≤ R.error s n h a M ω := by
  let q := R.runs s ω.1
  let x := terminal n h a ω
  let X := terminalPos n h a ω
  let y := R.yieldAt n a M q.1
  let z := R.yieldAt n a M q.2
  let c := R.gapsTotal s h a ω
  have hx : x ≤ X := div_le_div_of_nonneg_right (le_max_left _ _) ha.le
  have hy : y ≤ max y 0 := le_max_left _ _
  have hz : z ≤ max z 0 := le_max_left _ _
  have hc' : 0 ≤ c := R.gapsTotal_nn s ha _ _
  have hd : 0 ≤ X^2 + ((max y 0)^2+(max z 0)^2) := by positivity
  change x+(y+z) ≤ c+(X^2+((max y 0)^2+(max z 0)^2))/M
  by_cases ht : -M < y ∧ -M < z ∧ c < M
  · exact (R.joined s ha hh hn hc (q := q) rfl ht.1 ht.2.1 ht.2.2).trans
      (le_add_of_nonneg_right (div_nonneg hd hM.le))
  have he : x+(y+z)-c ≤ X+max y 0+max z 0-M := by
    have hy' : 0 ≤ max y 0 := le_max_right _ _
    have hz' : 0 ≤ max z 0 := le_max_right _ _
    by_cases h₁ : -M < y
    · by_cases h₂ : -M < z
      · have h₃ := le_of_not_gt (fun h₃ => ht ⟨h₁,h₂,h₃⟩)
        linarith only [hx,hy,hz,h₃]
      linarith only [hx,hy,h₂,hz',hc']
    linarith only [hx,hz,h₁,hy',hc']
  rw [add_comm c,← sub_le_iff_le_add]
  apply he.trans
  rw [le_div_iff₀ hM]
  linarith only [sq_nonneg (X-M/2),sq_nonneg (max y 0-M/2),
    sq_nonneg (max z 0-M/2),sq_nonneg M]

end Strip

end
end KPZ.Turns
