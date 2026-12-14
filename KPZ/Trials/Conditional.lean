module

public import KPZ.Trials.Grid

@[expose] public section

namespace KPZ.Trials

open MeasureTheory Filter Set Penalty Road Local Junction Tests Activation
open scoped Classical
noncomputable section

variable {c : Setup} {J P T D R r t k m : ℕ} {ω : Inputs} {x y z : Point} {a b u v : ℝ}

variable {F : Filter ℕ} {C : ℕ → Setup} {p : ℝ}
variable {w : Fin k → Point} {H : ℕ}
variable {j : ℤ} {ε s s' : ℝ}
variable {L : ℕ}

variable {K : ℕ}

def failure (c : Setup) (P t R r : ℕ) (j : ℤ) (u : ℝ) :=
  low c.Λ (middle c t (R*t)) (cheap c P (R*t) (finish t j) (-u*r)) (threshold r)

theorem cost_goal (ha : 0 ≤ a) (hk : 2*(a*K+u) ≤ k) (ht : t ≤ K*r) (j : ℤ) :
    a*(finish t j).1 - k*((r:ℝ)/2) ≤ -u*r := by
  have hh : (t:ℝ) ≤ K*r := by exact_mod_cast ht
  simp only [finish,Int.cast_natCast]
  linarith only [mul_le_mul_of_nonneg_left hh ha,
    mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) r)]

theorem large_time (K : ℕ) {x : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ t : ℕ, r ≤ K*t → x ≤ ε*t := by
  have hu := tendsto_natCast_atTop_atTop.const_mul_atTop he
  filter_upwards [hu.eventually (eventually_gt_atTop (|x| * K))] with r hr t ht
  have ha := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr ht) he.le
  rw [Nat.cast_mul] at ha
  by_contra! hg
  change |x| * K < ε*r at hr
  linarith only [hr,ha,mul_le_mul_of_nonneg_right (hg.le.trans (le_abs_self _))
    (Nat.cast_nonneg (α := ℝ) K)]

theorem conditional_of_legs (hs : Spacing J P) (ht : 0 < T) (hK : 0 < K)
    (hv : 0 ≤ v) (hb : v < b) (hl : v+1 ≤ L) (ha : 0 < a)
    (hk : 0 < k) (hu : 2*(a*K+u) ≤ k)
    (hlg : ∀ p > (0:ℝ), ∃ m : ℕ, ∀ᶠ n in F, Legs (C n) P R a b p m)
    {η : ℝ} (hη : 0 < η) :
    ∃ A : ℕ, ∀ᶠ n in F, ∀ r : ℕ, A ≤ r →
      Trace.Frequent (inputs (C n).Λ) ((C n).saving P T) (exponent k) r →
      ∀ t : ℕ, r ≤ K*t → t ≤ K*r → ∀ j : ℤ, |(j:ℝ)| ≤ v*t →
        (inputs (C n).Λ).real (failure (C n) P t (L+R+1) r j u) ≤ η := by
  obtain ⟨ε,he⟩ := tolerance k hv hb
  let D := pad P T
  let Q := spatialSpacing P T
  have hQ : 2*savingRadius P T < Q := Nat.lt_succ_self _
  have hQ' : 0 < Q := by omega
  let α := density Q K ε
  have hα : 0 < α := density_pos hQ' hK he.pos
  obtain ⟨δ,hδ,hδ'⟩ := saving_trial hs ht hk (sq_pos_of_pos hα)
    (by positivity : 0 < (α+1)^2) hη
  obtain ⟨m,hm⟩ := hlg (δ/(k+1)) (by positivity)
  have hv' := (eventually_gt_atTop (0:ℕ)).and ((hδ' (attachmentBound P D)).and
    ((large_time K (x := 1) he.pos).and ((large_time K (x := D) he.pos).and
      (large_time K (x := m) he.pos))))
  obtain ⟨A,hA⟩ := eventually_atTop.mp hv'
  refine ⟨A,?_⟩
  filter_upwards [hm] with n hn r hr hf t h₁ h₂ j hj
  obtain ⟨hr',hz,hε,hD,hm'⟩ := hA r hr
  let d := ⌈α*r⌉₊
  let g := grid (k := k) (d := d) Q t j
  have hw (f : Fin k → Fin (d*d)) : Placed ε t j (fun i => g i (f i)) :=
    fun i => grid_close hQ' hK he.pos h₁ (hε _ h₁) j i (f i)
  have hco (f) := (hw f).course he hv hb hj (D := D) (m := m) (hD _ h₁) (hm' _ h₁)
  have hfi (f) := (hw f).fits he hv hb hj hl (D := D) (hD _ h₁) R
  obtain ⟨hlo,hup⟩ := grid_size hα hr'
  refine hz (C n) hf (z := g) hlo hup ?_ ?_ ?_ ?_
  · exact measurableSet_setOfPred.mpr (Realize.measurable_travel _ _ _ _ _ _)
  · intro i l
    exact (hw (fun _ => l)).inside he (hD _ h₁) (hfi _) (C n) i
  · apply full_separation _ (fun i _ _ => grid_distinct hQ t j i) hco
    have := pad_large P T
    unfold D
    omega
  · exact fun f => (hco f).connects (hfi f) hs hr' le_rfl ha.le (cost_goal ha.le hu h₂ j) hn

theorem conditional_success [F.NeBot] (hs : Spacing J P) (ht : 0 < T) (hK : 0 < K)
    (hv : 0 ≤ v) (hi : Realize.Interior F C P v) :
    ∃ R : ℕ, v+1 ≤ (R:ℝ) ∧ ∀ u : ℝ, ∃ δ > (0:ℝ), ∀ η > (0:ℝ), ∃ A : ℕ, ∀ᶠ n in F,
      ∀ r : ℕ, A ≤ r → Trace.Frequent (inputs (C n).Λ) ((C n).saving P T) δ r →
      ∀ t : ℕ, r ≤ K*t → t ≤ K*r → ∀ j : ℤ, |(j:ℝ)| ≤ v*t →
        (inputs (C n).Λ).real (failure (C n) P t R r j u) ≤ η := by
  obtain ⟨x,hx,hv'⟩ := hi
  rw [abs_of_nonneg hv] at hv'
  obtain ⟨b,hb,hb'⟩ := exists_between hv'
  have hb₀ := hv.trans hb.le
  obtain ⟨R,a,ha,hlg⟩ := legs hs hb₀
    (show Realize.Interior F C P b from ⟨x,hx,by rwa [abs_of_nonneg hb₀]⟩)
  obtain ⟨L,hL⟩ := exists_nat_gt (v+1)
  refine ⟨L+R+1,?_,fun u => ?_⟩
  · push_cast
    linarith [Nat.cast_nonneg (α := ℝ) R]
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(a*K+u))
  have hku : 2*(a*K+u) ≤ ((k+1:ℕ):ℝ) := by push_cast; linarith only [hk]
  exact ⟨exponent (k+1),exponent_pos _,fun η hη =>
    conditional_of_legs hs ht hK hv hb hL.le ha (Nat.succ_pos k) hku hlg hη⟩

end
end KPZ.Trials
