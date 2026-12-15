module

public import KPZ.EnvelopeBoxes.Bridge

@[expose] public section

namespace KPZ.EnvelopeBoxes

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier PressureBlocks BoxBounds Intervals
noncomputable section

variable {t : ℝ≥0} {m D u s a : ℝ} {x y : ℤ}

open ClockPath
variable {r : ℝ≥0} {k T L M : ℝ} {n i : ℕ} {w : ℝ → Slice} {B : Box}

theorem Cut.center_near (h : Refines k t r a) (c : Cut r k T i n)
    (hn : Near t a n x y) {z z' : ℤ} (hz : x ∈ cellBox t a k z)
    (hz' : y ∈ cellBox t a k z') (hsame : x=y → z=z') :
    Central t a c.middle z z' := by
  have hh : (c.left:ℝ) + c.middle + c.right = n := by exact_mod_cast c.total
  refine ⟨by linarith only [hh,hn.1,Nat.cast_nonneg (α := ℝ) c.left,
    Nat.cast_nonneg (α := ℝ) c.right],?_⟩
  rcases hn.2 with h₁|⟨h₀,h₁⟩
  · exact Or.inl (hsame h₁)
  refine Or.inr ⟨?_,?_⟩
  · have hu : 128*(r:ℝ) ≤ t := h.ratio.symm ▸
      mul_le_mul_of_nonneg_right h.large r.coe_nonneg
    linarith only [hu,hh,c.left_upper,c.right_upper,h₀,h.fine.time]
  have hk : 0 < k := by linarith only [h.large]
  have hw := h.coarse.width_pos
  have hv : widthAt t a / k ≤ widthAt t a / 128 := by
    gcongr
    exact h.large
  have hx := abs_le.mp (mem_band.mp hz)
  have hy := abs_le.mp (mem_band.mp hz')
  exact abs_le.mpr ⟨by linarith only [hx.1,hy.2,(abs_le.mp h₁).1,hv,hw],
    by linarith only [hx.2,hy.1,(abs_le.mp h₁).2,hv,hw]⟩

abbrev Labels (k D : ℝ) := Fin (siteCount k D)

def Windows (T D k : ℝ) (t r : ℝ≥0) (a s : ℝ) (z : Labels k D → ℤ)
    (w : ℝ → Slice) (L : ℝ) :=
  ∀ p : Index k T, ∀ j : Labels k D,
    Travel T r (a/8) (s+tick r p) (cellBox t a k (z j)) w ∧
    Budget T r (a/8) (s+tick r p) (cellBox t a k (z j)) w L

def Links (T D k : ℝ) (t r : ℝ≥0) (a s : ℝ) (z : Labels k D → ℤ)
    (w : ℝ → Slice) (M : ℝ) :=
  ∀ p q : Index k T, ∀ j j' : Labels k D,
    Bridge r t a s p q (z j) (z j') w M

variable {z : Labels k D → ℤ}

theorem Windows.leg (hw : Windows T D k t r a s z w L) (hT : 2 ≤ T)
    {j : Labels k D} (hx : x ∈ cellBox t a k (z j)) (hy : y ∈ cellBox t a k (z j))
    (hi : ∃ p : Index k T, ∃ l : ℕ, i = tick r p + l ∧ (l:ℝ) ≤ T*r)
    (hn : Near r (a/8) n x y) :
    ∀ ε : ℝ, 0 < ε → Passage (blocks w (s+i) n) {x} {y} (L+ε) := by
  obtain ⟨p,l,rfl,hl⟩ := hi
  rw [Nat.cast_add,← add_assoc]
  exact (hw p j).1.extend (hw p j).2 hT hl hx hy hn

theorem Cut.cross (h : Refines k t r a) (hT : 2 ≤ T) (c : Cut r k T i n)
    (hw : Regular w) (hb : Windows T D k t r a s z w L) (hm : Links T D k t r a s z w M)
    (hi : (i:ℝ) ≤ T*t) (hn : Near t a n x y) {j j' : Labels k D}
    (hx : x ∈ cellBox t a k (z j)) (hy : y ∈ cellBox t a k (z j'))
    (hsame : x=y → z j=z j') :
    cost {x} {y} (blocks w (s+i) n) ≤ L+M+L := by
  have hl : Near r (a/8) c.left x (z j) := by
    refine ⟨by linarith only [c.left_upper,h.fine.time],Or.inr ⟨c.left_lower,?_⟩⟩
    rw [abs_sub_comm]
    linarith only [mem_band.mp hx,h.width,h.fine.width_pos]
  have hr : Near r (a/8) c.right (z j') y := by
    refine ⟨by linarith only [c.right_upper,h.fine.time],Or.inr ⟨c.right_lower,?_⟩⟩
    linarith only [mem_band.mp hy,h.width,h.fine.width_pos]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  have h₁ := hb.leg hT hx (h.center _) (h.start (by linarith) hi) hl _ hp
  have h₂ := hm c.p c.q j j'
  unfold Bridge at h₂
  rw [← c.ends,Nat.add_sub_cancel_left] at h₂
  have h₂' := h₂ c.center (c.center_near h hn hx hy hsame) _ hp
  have h₃ := hb.leg hT (h.center _) hy
    (i := tick r c.q) ⟨c.q,0,by simp,by rw [Nat.cast_zero]; exact mul_nonneg (by linarith) r.coe_nonneg⟩ hr _ hp
  rw [← c.ends,← c.begins,Nat.cast_add,Nat.cast_add,
    ← add_assoc s,← add_assoc s] at h₃
  rw [← c.begins,Nat.cast_add,← add_assoc] at h₂'
  rw [← c.total]
  exact (stitch hw (stitch hw h₁ h₂') (by rw [Nat.cast_add,← add_assoc]; exact h₃)).bound.trans_eq (by ring)

theorem Refines.chain (h : Refines k t r a) (hT : 2 ≤ T) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hz : ∀ x ∈ B, ∃ i, x ∈ cellBox t a k (z i))
    (hw : Regular w) (hb : Windows T D k t r a s z w L) (hm : Links T D k t r a s z w M) :
    Budget T t a s B w (L+M+L) := by
  classical
  choose f hf using hz
  rintro ⟨⟨i,n⟩,x,y⟩ hij
  change cost {x} {y} (blocks w (s+i) n) ≤ _
  rcases Finset.mem_insert.mp hij with h₀|h₀
  · have hn : n = 0 := by injection h₀ with he; injection he
    subst n
    exact (capped_upper _ _).trans (by simp;positivity)
  obtain ⟨hj,hn⟩ := Finset.mem_filter.mp h₀
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hj
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp h₂
  have hi : (i:ℝ) ≤ T*t := (Nat.cast_le.mpr (Nat.le_of_lt_succ
    (Finset.mem_range.mp (Finset.mem_product.mp h₁).1))).trans
    (Nat.floor_le (mul_nonneg (by linarith) t.coe_nonneg))
  change Near t a n x y at hn
  rcases le_or_gt (n:ℝ) (2*r) with hs|hs
  · have hxy : x = y := hn.2.resolve_right fun he => by
      have hu := mul_le_mul_of_nonneg_right h.large r.coe_nonneg
      linarith only [h.ratio,he.1,hs,h.fine.time,hu]
    subst y
    have hh := hb.leg hT (hf x hx) (hf x hx) (h.start (by linarith) hi)
      (n := n) ⟨hs,Or.inl rfl⟩
    apply le_trans (b := L)
    · exact le_of_forall_pos_le_add fun ε hε => (hh ε hε).bound
    linarith
  obtain ⟨c⟩ := h.divide hi hn.1 hs
  exact c.cross h hT hw hb hm hi hn (hf x hx) (hf y hy) (fun he => by subst y;rfl)

end
end KPZ.EnvelopeBoxes
