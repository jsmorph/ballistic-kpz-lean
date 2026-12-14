module

public import KPZ.Lower.Locality

@[expose] public section

namespace KPZ.Lower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull

def rect (c : Setup) (z : Point) (H W : ℕ) : Set Vertex :=
  {v | |c.row v-z.1| ≤ (H:ℤ) ∧ |c.column v-z.2| ≤ (W:ℤ)}

def fails (c : Setup) (P : ℕ) (h K e : ℝ) (S : Set Vertex) (ω : Inputs) :=
  failure c P h K e S ω ∨ failure c P (-h) K e S ω

variable {J P T R H W : ℕ} {U : Ultrafilter ℕ} {C : ℕ → Setup}
  {c : Setup} {h K e ξ p q M : ℝ} {a b : Marked} {x y z : Point} {w : List Vertex}
  {ω : Inputs} {S : Set Vertex}

theorem rect_subset (c : Setup) (z : Point) (ht : H ≤ T) (hw : W ≤ T) :
    rect c z H W ⊆ c.around z T := by
  intro v hv
  exact distance_bounds.mpr ⟨hv.1.trans (by exact_mod_cast ht),hv.2.trans (by exact_mod_cast hw)⟩

theorem fails_measurable (c : Setup) (P : ℕ) (h K e : ℝ) (S : Set Vertex) :
    Measurable (fails c P h K e S) :=
  (failure_measurable _ _ _ _ _ _).or (failure_measurable _ _ _ _ _ _)

theorem fails_uses (c : Setup) (hs : Spacing J P) (h K e : ℝ) (S : Set Vertex) :
    Uses (region c P S) (fails c P h K e S) := by
  intro ω η he
  rw [fails,fails,failure_uses _ hs h K e S ω η he,failure_uses _ hs (-h) K e S ω η he]

theorem pass (ha : c.Available P x ω a) (hb : c.Available P y ω b)
    (hf : c.Follows ω a b q w) (hw : ∀ v ∈ a.point::w, v ∈ S)
    (hg : ¬failure c P h K e S ω) :
    line h K (c.tile b.point)-line h K (c.tile a.point)-e ≤ q :=
  le_of_not_gt (fun hq => hg ⟨x,y,a,b,q,w,ha,hb,hf,hw,hq⟩)

theorem pass_abs (ha : c.Available P x ω a) (hb : c.Available P y ω b)
    (hf : c.Follows ω a b q w) (hw : ∀ v ∈ a.point::w, v ∈ S)
    (hg : ¬fails c P h K e S ω) :
    h*|(c.column b.point:ℝ)-c.column a.point| - K*((c.row b.point:ℝ)-c.row a.point)-e ≤ q := by
  have h₁ := pass ha hb hf hw (not_or.mp hg).1
  have h₂ := pass ha hb hf hw (not_or.mp hg).2
  simp only [line,Setup.tile] at h₁ h₂
  rw [abs_eq_max_neg]
  rcases le_total ((c.column b.point:ℝ)-c.column a.point)
    (-((c.column b.point:ℝ)-c.column a.point)) with hl|hl
  · rw [max_eq_right hl]
    linarith only [h₂]
  rw [max_eq_left hl]
  linarith only [h₁]

theorem two_signs (hs : Spacing J P) (hK : Supports (U:Filter ℕ) C P h K)
    (R : ℕ) (hx : 0 < ξ) (hp : 0 < p) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ), ∀ z : Point, ∀ S ⊆ (C n).around z (R*T),
      (inputs (C n).Λ).real {ω | fails (C n) P h K (ξ*T) S ω} ≤ p := by
  filter_upwards [local_lower hs hK R hx (half_pos hp),local_lower hs hK.reflect R hx
    (half_pos hp)] with T h₁ h₂
  filter_upwards [h₁,h₂] with n ha hb
  intro z S hv
  change (inputs (C n).Λ).real ({ω | failure (C n) P h K (ξ*T) S ω} ∪
    {ω | failure (C n) P (-h) K (ξ*T) S ω}) ≤ p
  apply (measureReal_union_le _ _).trans
  exact (add_le_add ((measureReal_mono (failure_mono hv le_rfl) (measure_ne_top _ _)).trans (ha z))
    ((measureReal_mono (failure_mono hv le_rfl) (measure_ne_top _ _)).trans (hb z))).trans_eq
      (add_halves p)

theorem shortfast (hs : Spacing J P) (hK : Supports (U:Filter ℕ) C P h K)
    (H R : ℕ) (hx : 0 < ξ) (hp : 0 < p) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ), ∀ z : Point,
      (inputs (C n).Λ).real
        {ω | fails (C n) P h K (ξ/2*T) (rect (C n) z H (R*T)) ω} ≤ p ∧
      ∀ ω, ¬fails (C n) P h K (ξ/2*T) (rect (C n) z H (R*T)) ω →
        ∀ x y a b q w, (C n).Available P x ω a → (C n).Available P y ω b →
        (C n).Follows ω a b q w → (∀ v ∈ a.point::w, v ∈ rect (C n) z H (R*T)) →
        h*|((C n).column b.point:ℝ)-(C n).column a.point| - ξ*T ≤ q := by
  filter_upwards [two_signs hs hK (R+1) (half_pos hx) hp,eventually_ge_atTop H,
    eventual_small (|K| * (2*H)) (half_pos hx)] with T ht ht' he
  filter_upwards [ht] with n hn
  intro z
  refine ⟨hn z _ (rect_subset _ _ (by rw [add_mul,one_mul]; omega)
    (Nat.mul_le_mul_right _ (by omega))),?_⟩
  intro ω hg x y a b q w ha hb hf hw
  have hm := pass_abs ha hb hf hw hg
  have h₁ := (hw _ List.mem_cons_self).1
  have h₂ := (hw _ hf.last).1
  rw [abs_le] at h₁ h₂
  have hu : |((C n).row b.point:ℝ)-(C n).row a.point| ≤ 2*H := by
    exact_mod_cast (show |(C n).row b.point-(C n).row a.point| ≤ 2*(H:ℤ) by rw [abs_le]; omega)
  have hh := (mul_le_mul_of_nonneg_left hu (abs_nonneg K)).trans he
  rw [← abs_mul,abs_le] at hh
  linarith only [hm,hh.2]

theorem longfast (hs : Spacing J P)
    (hm : ∀ x ∈ attainable (U:Filter ℕ) C P, |x.1| ≤ M)
    (hh : 0 ≤ h) (R : ℕ) (hx : 0 < ξ) (hp : 0 < p) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ), ∀ z : Point, ∀ S ⊆ (C n).around z (R*T),
      (inputs (C n).Λ).real {ω | fails (C n) P h (h*M) (ξ*T) S ω} ≤ p := by
  apply two_signs hs _ R hx hp
  intro x hx
  exact (sub_le_self _ (Hull.nonneg hx)).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hm x hx)) hh)

end
end KPZ.Lower
