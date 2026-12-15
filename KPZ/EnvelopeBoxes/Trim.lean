module

public import KPZ.EnvelopeBoxes.Point

@[expose] public section

namespace KPZ.EnvelopeBoxes

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier PressureBlocks BoxBounds Intervals
noncomputable section

variable {t : ℝ≥0} {m D u s a : ℝ} {x y : ℤ}

open ClockPath HeightMoments Barrier.RealTime
variable {w : ℝ → Slice} {b c d L : ℝ} {D : Box} {p q : List ℕ}

private theorem suffix {r : History} (hp : Itinerary r x y p)
    (he : ∀ j ∈ r, j ∉ band y 1) : x = y := by
  induction hp with
  | nil => rfl
  | skip _ _ ih => exact ih fun j hj => he j (List.mem_cons_of_mem _ hj)
  | @act x y r p move hp ih =>
    have h := ih fun j hj => he j (List.mem_cons_of_mem _ hj)
    exfalso
    apply he x List.mem_cons_self
    rw [mem_band,← h]
    cases move <;> simp [Move.dest]

private theorem stopped (hw : Regular w) (hd : b ≤ d)
    (he : w d (band y 1) = w b (band y 1)) (D : Box) :
    ∀ j ∈ BoxBounds.read w b d D, j ∉ band y 1 := by
  let A := band y 1
  have hm := BoxBounds.consistent hw hd
  have hz : BoxBounds.read w b d A = [] := by simp [BoxBounds.read,A,he]
  rw [← hm A (A ∪ D) Finset.subset_union_left] at hz
  intro j hj hj'
  have h := (hm.sublist (Finset.subset_union_right (s₁ := A))).subset hj
  have h' : j ∈ restrict A (BoxBounds.read w b d (A ∪ D)) := by
    change j ∈ A at hj'
    simp [restrict,h,hj']
  rw [hz] at h'
  exact List.not_mem_nil h'

theorem right_gap (hw : Regular w) (b : ℝ) (D : Box) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, b ≤ d → d < b+δ → w d D = w b D := by
  have hb : ∀ᶠ u in 𝓝[>] b, b < u := self_mem_nhdsWithin
  obtain ⟨u,hu,he⟩ := (hb.and (hw.right b D)).exists
  refine ⟨u-b,sub_pos.mpr hu,?_⟩
  intro d hd hd'
  have h : d ≤ u := by linarith
  have hh := hw.prefix hd D
  apply (List.IsPrefix.eq_of_length hh _).symm
  exact le_antisymm hh.length_le (by simpa only [he] using (hw.prefix h D).length_le)

private theorem ledger_portion (hw : Regular w) (hcd : c ≤ d)
    (hl : Under (d-c).toNNReal (ledger (BoxBounds.timeline w c) D p) L)
    (hcu : c ≤ u) {v : ℝ} (huv : u ≤ v) (hvd : v ≤ d) :
    speed*(v-u) - (tally w c D p v - tally w c D p u) ≤ L := by
  let f := ledger (BoxBounds.timeline w c) D p
  have hf (q : ℝ) : f q = tally w c D p (c+q) := by simp [f,ledger,BoxBounds.timeline,tally]
  have hm : Extension (d-c).toNNReal f f := by
    refine ⟨?_,Set.eqOn_refl _ _⟩
    intro j hj k _ hjk
    rw [hf,hf]
    exact tally_mono hw (le_add_of_nonneg_right hj.1) (add_le_add_right hjk c)
  have hu : u-c ∈ Icc 0 ((d-c).toNNReal:ℝ) := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hcd)]
    exact ⟨sub_nonneg.mpr hcu,sub_le_sub_right (huv.trans hvd) c⟩
  have hv : v-c ∈ Icc 0 ((d-c).toNNReal:ℝ) := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hcd)]
    exact ⟨sub_nonneg.mpr (hcu.trans huv),sub_le_sub_right hvd c⟩
  have he := hm.under.mp hl ⟨u-c,hu,v-c,hv,by linarith,rfl⟩
  simpa only [hf,add_sub_cancel,sub_sub_sub_cancel_right] using he

private theorem tally_prefix (hw : Regular w) (hac : a ≤ c)
    (hp : Itinerary (BoxBounds.read w a c D) x x p) (q : List ℕ)
    (hcu : c ≤ u) (hub : u ≤ b) :
    tally w a D (p ++ q.take (BoxBounds.read w c b D).length) u = p.sum + tally w c D q u := by
  have hh := (read_sublist hw le_rfl hcu hub D).length_le
  rw [tally,tally,read_append hw hac hcu,List.length_append,← hp.length,
    earned,earned,List.take_length_add_append,List.take_take,min_eq_left hh,
    List.sum_append,Nat.cast_add]

private theorem trim_itinerary (hw : Regular w) (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d)
    (he : w d (band y 1) = w b (band y 1))
    (h : PassageAt (d-c).toNNReal {x} {y} (BoxBounds.timeline w c) L) :
    BoxBounds.Z w a b x y ≤ L + speed*(c-a) := by
  obtain ⟨D,p,⟨x',hx,y',hy,hyD,hp⟩,hl⟩ := h
  rw [Set.mem_singleton_iff] at hx hy
  subst x' y'
  have hcd := hcb.trans hbd
  simp only [BoxBounds.timeline,add_zero,Real.coe_toNNReal _ (sub_nonneg.mpr hcd),
    add_sub_cancel] at hp
  rw [read_append hw hcb hbd] at hp
  obtain ⟨z,h₁,h₂⟩ := hp.split
  have hz := suffix h₂ (stopped hw hbd he D)
  subst z
  obtain ⟨q,hq,_⟩ := itinerary_of_leg (Leg.wait (BoxBounds.read w a c D) x)
  let l := q ++ p.take (BoxBounds.read w c b D).length
  have ht : Itinerary (BoxBounds.read w a b D) x y l := by
    rw [read_append hw hac hcb]
    exact hq.append h₁
  refine Z_bound (hac.trans hcb) hyD ht ?_
  intro u v hau huv hvb
  by_cases hvc : v ≤ c
  · have hm := tally_mono (B := D) (p := l) hw hau huv
    linarith only [hm,hl.nonneg,mul_le_mul_of_nonneg_left (show v-u ≤ c-a by linarith) speed_pos.le]
  have hcv := le_of_not_ge hvc
  have hmc : c ≤ max u c := le_max_right _ _
  have hmv := max_le huv hcv
  have hf := ledger_portion hw hcd hl hmc hmv (hvb.trans hbd)
  have hu' : max u c ≤ u+(c-a) := max_le (by linarith) (by linarith)
  have hm := tally_mono (B := D) (p := l) hw hau (le_max_left u c)
  have h₃ : tally w a D l (max u c) = q.sum + tally w c D p (max u c) :=
    tally_prefix hw hac hq p hmc (hmv.trans hvb)
  have h₄ : tally w a D l v = q.sum + tally w c D p v :=
    tally_prefix hw hac hq p hcv hvb
  linarith only [h₃,h₄,hm,hf,mul_le_mul_of_nonneg_left hu' speed_pos.le]

theorem trim (hw : Regular w) (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d)
    (he : w d (band y 1) = w b (band y 1)) :
    BoxBounds.Z w a b x y ≤ BoxBounds.Z w c d x y + speed*(c-a) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hcd := hcb.trans hbd
  rcases le_total (BoxBounds.Z w c d x y + ε) (speed*(d-c)) with h|h
  · have hh : BoxBounds.Z w c d x y < BoxBounds.Z w c d x y + ε :=
      lt_add_of_pos_right _ hε
    have hp := of_clipped_lt hh (by rw [Real.coe_toNNReal _ (sub_nonneg.mpr hcd)];exact h)
    exact (trim_itinerary hw hac hcb hbd he hp).trans_eq (by ring)
  linarith only [h, BoxBounds.Z_le w (hac.trans hcb) x y,
    mul_le_mul_of_nonneg_left hbd speed_pos.le]

end
end KPZ.EnvelopeBoxes
