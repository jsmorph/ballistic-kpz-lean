module

public import KPZ.FreeWindow.Records
public import KPZ.Packing.Mesh

@[expose] public section

namespace KPZ.FreeWindow

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

open Intervals ClockPath BoxBounds Records

variable {b m R ε A c a d e f u v q K p : ℝ} {D B : Box} {w : ℝ → Slice}
  {i j : ℤ} {s n k k₀ L : ℕ} {r : History} {π : ℝ → ℤ} {g : ℝ → ℕ}

variable {H z T : ℝ}

def Bad (b H R z : ℝ) (ξ : Timeline) :=
  ∃ (a d : ℝ) (i : ℤ) (P : ℝ → List Move),
    -H ≤ a ∧ a ≤ d ∧ d ≤ H ∧
    Trajectory (fun t => clocksAt (timeShift (-H) ξ) (H+t)) a d i P ∧
    OnStrip b 0 0 R a d (site i P) ∧
    (defect b (slopePlus b) (site i P) (gain P) a d < -z ∨
     defect b (slopeMinus b) (site i P) (gain P) a d < -z)

theorem Safe.shift (h : Safe w b (-(b*H)) R m z 0 T)
    (ht : 2*H ≤ T) (ha : -H ≤ a) (had : a ≤ d) (hd : d ≤ H)
    (hp : Allowed (fun t => w (H+t)) a d π g) (hx : OnStrip b 0 0 R a d π) :
    -z ≤ defect b m π g a d := by
  have h₁ : Allowed w (H+a) (H+d) (fun t => π (t-H)) (fun t => g (t-H)) := by
    intro u v hu huv hv
    simpa only [BoxBounds.read,add_sub_cancel] using
      hp (u-H) (v-H) (by linarith) (by linarith) (by linarith)
  have h₂ : OnStrip b (-(b*H)) 0 R (H+a) (H+d) (fun t => π (t-H)) := by
    rintro u ⟨hu,hv⟩
    rw [show -(b*H)+b*(u-0) = 0+b*(u-H-0) by ring]
    exact hx _ ⟨by linarith,by linarith⟩
  have he := h (by linarith) (by linarith) (by linarith) h₁ h₂
  simpa only [defect,add_sub_cancel_left,add_sub_add_left_eq_sub] using he

theorem bound (hb : |b| < 1) (hK : 100 ≤ K) (hp : 0 < p) (hp' : p < 1)
    (hA : 0 < A) (hR : 0 < R) (he : 0 < ε) (hq : 0 < q) (k₀ : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L, RecordAt b K p k₀ k L →
      process.real {ξ | Bad b (A*L) (R*2^k) (ε*2^k) ξ} ≤ q := by
  obtain ⟨s,hs⟩ := exists_nat_gt (2*A)
  have hs' : 0 < s := Nat.cast_pos.mp (lt_trans (by positivity) hs)
  have hm := Packing.mesh_good hb hK hp hp'
  have h₁ := scale hb (half_pos hR) (half_pos he) (half_pos hq) hm
    (fast_strip hb (.inl rfl)) s hs'
  have h₂ := scale hb (half_pos hR) (half_pos he) (half_pos hq) hm
    (fast_strip hb (.inr rfl)) s hs'
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (h₁.and h₂),
    ready hb hK hp hp' k₀] with k h hr L hl
  have h₀ := ((h.1 _ L (hr L hl) (-(b*(A*L)))).and
    (h.2 _ L (hr L hl) (-(b*(A*L))))).pull (timeShift_law (-(A*L)))
  rw [add_halves,pow_succ,show R/2*(2^k*2) = R*2^k by ring,
    show ε/2*(2^k*2) = ε*2^k by ring] at h₀
  have ht : 2*(A*L) ≤ s*((3*L:ℕ):ℝ) := by
    push_cast
    linarith [mul_le_mul_of_nonneg_right hs.le (Nat.cast_nonneg L),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (Nat.cast_nonneg L)]
  apply le_trans _ h₀
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ξ ⟨a,d,i,P,ha,had,hd,hw,hx,hf⟩ ⟨hl,hr⟩
  exact hf.elim (hl.shift ht ha had hd hw.allowed hx).not_gt
    (hr.shift ht ha had hd hw.allowed hx).not_gt

theorem lemma_5_3 {α : Type*} {l : Filter α} {k L : α → ℕ}
    (hb : |b| < 1) (hK : 100 ≤ K) (hp : 0 < p) (hp' : p < 1)
    (hA : 0 < A) (hR : 0 < R) (he : 0 < ε)
    (hk : Tendsto k l atTop) (hl : ∀ᶠ j in l, RecordAt b K p k₀ (k j) (L j)) :
    Tendsto (fun j => process.real {ξ | Bad b (A*L j) (R*2^(k j)) (ε*2^(k j)) ξ})
      l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun q hq => Eventually.of_forall fun _ =>
    hq.trans_le measureReal_nonneg,fun q hq => ?_⟩
  filter_upwards [hl,hk.eventually (bound hb hK hp hp' hA hR he (half_pos hq) k₀)]
    with j hj h
  exact (h _ hj).trans_lt (half_lt_self hq)

end
end KPZ.FreeWindow
