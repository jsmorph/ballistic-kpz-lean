module

public import KPZ.Matching.Rows

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open ShortRows

variable {N : ℝ≥0} {T : Scale} {A B : World N} {P : Seed T A} {Q : Seed T B}
    {s : Row → ℝ} {y z : Input} {a b : ℝ} {i j : ℤ} {w : List Move}

/-- The input assignment y includes the allowed filling.  The modified
assignment z uses the four successful rows and the same filling. -/
structure Change (P : Seed T A) (Q : Seed T B) (s : Row → ℝ) (y z : Input) : Prop where
  fine : T.Fine
  localRows : RegularOn T y
  old : A.At T.S y
  new : A.At T.S z
  oldSound : Coarse.Sound T.S y
  newSound : Coarse.Sound T.S z
  large : ∀ i, 10*T.H ≤ s i
  early : read z A.first (-2*T.r) = read y A.first (-2*T.r)
  late : read z (2*T.r) A.last = read y (2*T.r) A.last
  center : ∀ ⦃a b : ℝ⦄, -(T.r:ℝ)/2 ≤ a → b ≤ (T.r:ℝ)/2 → read z a b = read y a b
  outside : ∀ ⦃a b : ℝ⦄, (b ≤ -(T.r:ℝ) ∨ (T.r:ℝ) ≤ a) → read y a b = read A.y a b
  far : ∀ m x, ¬ NearZero T.r T.D x → y (m,x) = A.y (m,x)
  common : ∀ ⦃a b : ℝ⦄, -(T.r:ℝ) ≤ a → b ≤ T.r → (b ≤ -T.gate ∨ T.gate ≤ a) →
    ∀ ⦃m⦄, ⌊a⌋ ≤ m → m < ⌈b⌉ → ∀ ⦃x⦄, NearZero T.r T.D x → y (m,x) = B.y (m,x)
  first : Outcome P.firstData T.S (-2*T.r) (-T.r) (s .negOuter) T.H T.e y z
  second : Outcome Q.secondData T.S (-T.r) (-(T.r:ℝ)/2) (s .negInner) T.H T.e y z
  third : Outcome Q.thirdData T.S ((T.r:ℝ)/2) T.r (s .posInner) T.H T.e y z
  fourth : Outcome P.fourthData T.S T.r (2*T.r) (s .posOuter) T.H T.e y z

theorem copy_segment (hy : Regular y) (hz : Regular z)
    (hw : Segment (read y a b) i w)
    (he : ∀ m, ⌊a⌋ ≤ m → m < ⌈b⌉ → ∀ x, visits i w x → y (m,x) = z (m,x)) :
    Segment (read z a b) i w := by
  classical
  obtain ⟨D,hD⟩ := (Coarse.confined i w).exists
  let K := D.filter (visits i w)
  have hi : inside K i w := inside.of_visits fun _ h =>
    Finset.mem_filter.mpr ⟨h.mem hD,h⟩
  apply hi.segment (hz.consistent _ _)
  rw [local_read (w := y) (fun m hm hn x hx => (he m hm hn _ (Finset.mem_filter.mp hx).2).symm)]
  exact hw.at_box (hy.consistent _ _) hi

namespace Change

variable (E : Change P Q s y z)
include E

theorem away (hw : Segment (read y a b) i w)
    (hn : ∀ x, visits i w x → ¬NearZero T.r T.D x) :
    Segment (read A.y a b) i w :=
  copy_segment E.old.reg P.sound.reg hw (fun m _ _ x hx => E.far m x (hn x hx))

theorem toInner (ha : -(T.r:ℝ) ≤ a) (hb : b ≤ T.r) (hc : b ≤ -T.gate ∨ T.gate ≤ a)
    (hw : Segment (read y a b) i w) (hr : Boxed T.r T.D i w) :
    Segment (read B.y a b) i w :=
  copy_segment E.old.reg Q.sound.reg hw (fun _ hm hn _ hx => E.common ha hb hc hm hn (hr hx))

theorem fromInner (ha : -(T.r:ℝ) ≤ a) (hb : b ≤ T.r) (hc : b ≤ -T.gate ∨ T.gate ≤ a)
    (hw : Segment (read B.y a b) i w) (hr : Boxed T.r T.D i w) :
    Segment (read y a b) i w :=
  copy_segment Q.sound.reg E.old.reg hw (fun _ hm hn _ hx => (E.common ha hb hc hm hn (hr hx)).symm)

theorem early_eq : read z A.first (-2*T.r) = read A.y A.first (-2*T.r) :=
  E.early.trans (E.outside (.inl (by linarith only [T.real_pos])))

theorem late_eq : read z (2*T.r) A.last = read A.y (2*T.r) A.last :=
  E.late.trans (E.outside (.inr (by linarith only [T.real_pos])))

theorem incoming (m : Bool) :
    ∃ g, A.Front m z (-(T.r:ℝ)/2) (Q.exit m).pos g ∧
      (s .negOuter+s .negInner-5*T.t)*T.Z ≤ g+(Q.exit m).gain := by
  obtain ⟨p,hp,hp',h₁⟩ := E.first.crossing m
  obtain ⟨q,hq,hq',h₂⟩ := E.second.crossing m
  have h₃ := ((P.entry m).front.read_eq E.early_eq.symm).extend ⟨p,hp,hp',rfl⟩
    E.new T.m2 T.m1 (by linarith only [P.room.left,T.real_pos]) (by linarith only [T.real_pos])
  have h₄ := h₃.extend ⟨q,hq,hq',rfl⟩ E.new T.m1 T.mHalf
    (by linarith only [P.room.left,T.real_pos]) (by linarith only [T.real_pos])
  refine ⟨_,h₄,?_⟩
  change (_ - (-(P.entry m).gain/T.Z) - _)*T.Z ≤ _ at h₁
  change (_ - (Q.exit m).gain/T.Z - _)*T.Z ≤ _ at h₂
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ T.Z_pos.ne'] at h₁ h₂
  linarith only [h₁,h₂,(abs_le.mp (P.up_bound m)).1,
    mul_le_mul_of_nonneg_right T.τ_t T.Z_pos.le,
    mul_le_mul_of_nonneg_right (T.fine.trans T.short) T.Z_pos.le]

theorem outgoing :
    ∃ g, A.Back z ((T.r:ℝ)/2) Q.lower.pos g ∧
      (s .posInner+s .posOuter-2*T.t)*T.Z ≤ Q.lower.gain+g := by
  obtain ⟨p,hp,hp',h₁⟩ := E.third.crossing ()
  obtain ⟨q,hq,hq',h₂⟩ := E.fourth.crossing ()
  have h₃ := (P.upper.back.read_eq E.late_eq.symm).extend ⟨q,hq,hq',rfl⟩
    E.new T.p1 T.p2 (by linarith only [T.real_pos]) (by linarith only [P.room.right,T.real_pos])
  have h₄ := h₃.extend ⟨p,hp,hp',rfl⟩ E.new T.pHalf T.p1
    (by linarith only [T.real_pos]) (by linarith only [P.room.right,T.real_pos])
  refine ⟨_,h₄,?_⟩
  change (_ - Q.lower.gain/T.Z - _)*T.Z ≤ _ at h₁
  change (_ - (-P.upper.gain/T.Z) - _)*T.Z ≤ _ at h₂
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ T.Z_pos.ne'] at h₁ h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (T.fine.trans T.short) T.Z_pos.le]

end Change

end
end KPZ.Matching
