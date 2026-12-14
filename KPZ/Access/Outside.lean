module

public import KPZ.Access.Links
public import KPZ.Trials.Translate
public import KPZ.Panels.Debit

@[expose] public section

namespace KPZ.Access

open MeasureTheory Set Penalty Road Local Junction Filter
open scoped Classical
noncomputable section

variable {c : Setup} {J P B L N : ℕ} {ω : Inputs} {z x y : Point} {H p : ℝ}

open Activation Trials Tests

variable {t R r : ℕ} {j : ℤ} {l a b d : Marked} {ξ : Inputs}
  {u q : ℝ} {w : List Vertex} {X : ℤ → ℤ}

theorem early (ht : 4*nodeRadius P < t) {v : Point}
    (hv : v.1 ≤ (c.base x).1 + (nodeRadius P:ℤ)*c.f.layers) :
    v ∉ varied c t R x := by
  intro hm
  have h := hm.2.1
  simp only [Prod.fst_sub] at h
  have h₁ := mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr ht) (Int.ofNat_lt.mpr c.layers)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at h₁
  omega

theorem late (ht : 4*nodeRadius P < t) {v : Point}
    (hv : (c.base (finish t j+x)).1 - (nodeRadius P:ℤ)*c.f.layers ≤ v.1) :
    v ∉ varied c t R x := by
  intro hm
  have h := hm.2.2
  simp only [Prod.fst_sub] at h
  rw [c.base_add,Prod.fst_add] at hv
  simp only [Setup.base,finish] at hv
  have h₁ := mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr ht) (Int.ofNat_lt.mpr c.layers)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at h₁
  simp only [Setup.base] at h
  omega

theorem untouched {S : Set Point} {v : Point} (hv : v ∉ S) (ω ξ : Inputs) :
    Agree ω (resample S ω ξ) v := by
  have h := fill_inside (S := Sᶜ) hv ω ξ
  exact ⟨h.1.symm,h.2.symm⟩

theorem first_leg (ht : 4*nodeRadius P < t)
    (hp : c.Follows ω l (c.junction P x ω) q w) (R : ℕ) (ξ : Inputs) :
    let η := resample (varied c t R x) ω ξ
    c.Follows η l (c.junction P x η) q w := by
  let η := resample (varied c t R x) ω ξ
  have he : c.junction P x η = c.junction P x ω := by
    refine c.junction_uses P x η ω (fun _ hx => fill_inside (early ht ?_) _ _)
    have := (abs_le.mp hx.1).2
    omega
  dsimp only
  rw [show c.junction P x (resample _ ω ξ) = _ from he]
  apply hp.transfer
  intro v hv
  obtain ⟨_,_,_,_,_,_,_,hr⟩ := hp.choose_spec.1.split hv
  refine untouched (early ht ((cell_mono hr.time).trans ?_)) _ _
  have hm : 31006 ≤ nodeRadius P := by unfold nodeRadius Junction.radius; omega
  have hu := (abs_le.mp (box_mono c.drift.le hm (c.node_near P x ω)).1).2
  change (cell (c.node P x ω)).1 ≤ _
  omega

theorem last_leg (ht : 4*nodeRadius P < t)
    (hp : c.Follows ω (c.junction P (finish t j+x) ω) d q w) (R : ℕ) (ξ : Inputs) :
    let η := resample (varied c t R x) ω ξ
    c.Follows η (c.junction P (finish t j+x) η) d q w := by
  let η := resample (varied c t R x) ω ξ
  have he : c.junction P (finish t j+x) η = c.junction P (finish t j+x) ω := by
    refine c.junction_uses P _ η ω (fun _ hx => fill_inside (late (j := j) ht ?_) _ _)
    have := (abs_le.mp hx.1).1
    omega
  dsimp only
  rw [show c.junction P (finish t j+x) (resample _ ω ξ) = _ from he]
  apply hp.transfer
  intro v hv
  obtain ⟨_,_,_,_,_,_,hl,_⟩ := hp.choose_spec.1.split hv
  refine untouched (late (j := j) ht (le_trans ?_ (cell_mono hl.time))) _ _
  have hm : 31006 ≤ nodeRadius P := by unfold nodeRadius Junction.radius; omega
  have hu := (abs_le.mp (box_mono c.drift.le hm (c.node_near P (finish t j+x) ω)).1).1
  change _ ≤ (cell (c.node P (finish t j+x) ω)).1
  omega


theorem splice (ht : 4*nodeRadius P < t) (hX : Panels.steps X)
    (hl : Through X l.point) (ha : Through X a.point) (hb : Through X b.point)
    (hd : Through X d.point) (hl₀ : 0 ≤ l.point.height)
    (hla : l.point.height ≤ a.point.height) (hab : a.point.height ≤ b.point.height)
    (hbd : b.point.height ≤ d.point.height)
    (h₁ : c.Linked ω a (c.junction P x ω) (H*B) univ)
    (h₂ : c.Linked ω (c.junction P (finish t j+x) ω) b (H*B) univ)
    (hc : Panels.debit c X ω a - Panels.debit c X ω b + 2*H*B + r ≤ u*r)
    (hf : trial c P t R r j u x (resample (varied c t R x) ω ξ) ≠ 0) :
    ∃ q w, c.Follows (resample (varied c t R x) ω ξ) l d q w ∧
      q ≤ Panels.debit c X ω d - Panels.debit c X ω l - r := by
  obtain ⟨_,hℓ,_⟩ := Panels.debit_follows hX c ω (a := l) (b := a) hl ha hl₀ hla
  obtain ⟨_,hᵣ,_⟩ := Panels.debit_follows hX c ω (a := b) (b := d) hb hd
    (hl₀.trans (hla.trans hab)) hbd
  obtain ⟨v,_,hv,hv',_⟩ := h₁
  obtain ⟨z,_,hz,hz',_⟩ := h₂
  obtain ⟨s,_,hs,hs',_⟩ := trial_travel hf
  refine ⟨_,_,((first_leg ht (hℓ.append hv) R ξ).append hs).append
    (last_leg ht (hz.append hᵣ) R ξ),?_⟩
  linarith only [hc,(abs_le.mp hv').2,(abs_le.mp hz').2,hs']

end
end KPZ.Access
