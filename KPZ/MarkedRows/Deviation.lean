module

public import KPZ.MarkedRows.Exception
public import KPZ.MarkedRows.Excess

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Barrier Fields Centered Gain Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {n : ℕ} {s : ℝ≥0} {a b u v p A C D E K L U δ ε : ℝ}

def Accurate (s : ℝ≥0) (ε U C p : ℝ) (Y : Slice → ℝ) (G : Set Slice) :=
  ∀ ω ∈ G, ∀ R : ℝ, 1 ≤ R → R ≤ U → ∀ x y : ℤ,
    |(x:ℝ)| ≤ spatialWidth s → |(y:ℝ)-x| ≤ R*spatialWidth s → B s (y-x) ≤ R*beta s →
    passageScore x y ω ≠ ⊥ ∧
      ((Q0 s x y ω-B s (y-x))/beta s)^2 ≤ ε*(R+(Y ω)^p)+C

variable {Y : Slice → ℝ} {G : Set Slice}

theorem Accurate.translated {ω : Slice} {x y : ℤ} {r : ℝ}
    (h : Accurate s ε U C p Y G) (hs : 2 ≤ spatialWidth s)
    (hg : shifted s (x/size s) ω ∈ G) (hr : 1 ≤ r) (hu : r ≤ U)
    (hy : |(y:ℝ)-x| ≤ r*spatialWidth s) (hb : B s (y-x) ≤ r*beta s) :
    passageScore x y ω ≠ ⊥ ∧
      ((Q0 s x y ω-B s (y-x))/beta s)^2 ≤ ε*(r+(Y (shifted s (x/size s) ω))^p)+C := by
  let a := size s*(x/size s)
  have hy' : |((y-a:ℤ):ℝ)-↑(x-a)| ≤ r*spatialWidth s := by
    simpa only [Int.cast_sub,sub_sub_sub_cancel_right] using hy
  have hh := h _ hg _ hr hu _ (y-a) (bin_near hs x) hy' (by
    rwa [sub_sub_sub_cancel_right])
  simpa only [shifted,score_shift,Q0_shift,a,sub_add_cancel,sub_sub_sub_cancel_right] using hh

namespace Coupling

variable {W : Coupling μ s n} {T : W.Route D} {ω : Ω}

def observed (T : W.Route D) (Y : Slice → ℝ) (F : Ω → Sample n) (i : Fin n) (ω : Ω) :=
  Y (shifted s (T.x ω i.val/size s) (F ω i))

theorem local_bound (hs : 2 ≤ spatialWidth s) (h : Accurate s ε U C p Y G)
    (hg : Covered T U G ω) (ho : RegularSample (W.old ω))
    (hx : Chosen s (W.old ω) (T.x ω) (fun i => T.R i ω))
    (i : Fin n) (hr : RegularSample (W.replace i ω)) :
    W.increase i ω ^ 2 ≤
      2*ε*(2*T.R i ω + observed T Y W.old i ω ^ p + observed T Y W.new i ω ^ p) + 4*C := by
  let x := T.x ω i.val
  let y := T.x ω (i.val+1)
  have hu : T.R i ω ≤ U := (Finset.single_le_sum (f := fun j => T.R j ω)
    (fun j _ => zero_le_one.trans (T.one j ω)) (Finset.mem_univ i)).trans hg.1
  have hz : |((x/size s:ℤ):ℝ)| ≤ 3*U := by
    have h₀ : T.x ω 0 / size s = 0 := by simp [hx.start]
    have hv := variation_prefix (z := fun j => T.x ω j / size s) h₀ i
    exact hv.trans ((hx.variation hs).trans (mul_le_mul_of_nonneg_left hg.1 (by norm_num)))
  obtain ⟨h₁,h₂⟩ := hg.2 i _ hz
  have he := (h.translated hs h₁ (hx.one i) hu (hx.jump i) (hx.mean i)).2
  obtain ⟨hp,hf⟩ := h.translated hs h₂ (hx.one i) hu (hx.jump i) (hx.mean i)
  let a := (Q0 s x y (W.new ω i)-B s (y-x))/beta s
  let b := (Q0 s x y (W.old ω i)-B s (y-x))/beta s
  have hin : W.increase i ω ≤ max (a-b) 0 := by
    apply max_le_max _ le_rfl
    refine compare_step ho hr hx (fun j hj => W.other i j hj ω) (by rwa [W.same]) ?_
    rw [W.same,show a-b = (Q0 s x y (W.new ω i)-Q0 s x y (W.old ω i))/beta s by
      unfold a b;rw [← sub_div,sub_sub_sub_cancel_right],div_mul_cancel₀ _ (beta_pos s).ne']
  apply (square_bound (W.increase_nonneg i ω) hin).trans
  have ha : a^2 ≤ ε*(T.R i ω + observed T Y W.new i ω ^ p)+C := hf
  have hb : b^2 ≤ ε*(T.R i ω + observed T Y W.old i ω ^ p)+C := he
  linarith only [ha,hb]

end Coupling

end
end KPZ.MarkedRows
