module

public import KPZ.SelectedPaths.Levels

@[expose] public section

namespace KPZ.SelectedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω : Inputs} {u M a ε δ H p K : ℝ}
  {U : Ultrafilter ℕ} {C : ℕ → Setup}

open Sharp

structure Abrupt (g : Grid) (C : ℕ → Setup) (n : ℕ → ℕ) (w : ℕ → ℝ) : Prop where
  admissible : ∀ i, Admissible g.modulus (n i) (w i)
  frame : ∀ i, (C i).f = frame (C i).Λ g.s (n i) (w i)
  fine : Tendsto (fun i => n i * w i) atTop atTop
  cheap : Tendsto (fun i => n i * Penalty.deficit (C i).Λ (w i) / (C i).β) atTop (𝓝 0)
  high : ∀ δ : ℝ, 0 < δ → δ < 1/200 →
    Tendsto (fun i => n i * Penalty.deficit (C i).Λ ((1+δ)*w i) / (C i).β) atTop atTop

variable {g : Grid} {n : ℕ → ℕ} {w : ℕ → ℝ}

namespace Abrupt

theorem reindex (h : Abrupt g C n w) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Abrupt g (C ∘ φ) (n ∘ φ) (w ∘ φ) :=
  ⟨fun i => h.admissible (φ i),fun i => h.frame (φ i),h.fine.comp hφ.tendsto_atTop,
    h.cheap.comp hφ.tendsto_atTop,fun δ hd hd' => (h.high δ hd hd').comp hφ.tendsto_atTop⟩

theorem interior (h : Abrupt g C n w) (i : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/200) :
    |pace (C i) * ((1+δ)*g.speed)| < ((C i).Λ:ℝ)^10 := by
  have hi : 1 ≤ ((C i).Λ:ℝ)^10 := one_le_pow₀ (by exact_mod_cast (C i).valid)
  have hw := h.admissible i
  rw [mul_left_comm,(at_speed hw (h.frame i)).2,
    abs_of_nonneg (mul_nonneg (by positivity) hw.positive.le)]
  linarith only [hi,hw.upper,mul_le_mul_of_nonneg_right hd' hw.positive.le]

theorem equation (h : Abrupt g C n w) (i : ℕ) (u : ℝ) :
    penalty (C i) (u*g.speed) =
      (1+g.s)*(n i * Penalty.deficit (C i).Λ (u*w i) / (C i).β) := by
  obtain ⟨ht,hp⟩ := at_speed (h.admissible i) (h.frame i)
  rw [Tests.penalty,mul_left_comm (pace (C i)),hp,ht]
  ring

theorem vanishes (h : Abrupt g C n w) :
    Tendsto (fun i => penalty (C i) g.speed) atTop (𝓝 0) := by
  have hl := h.cheap.const_mul (1+g.s)
  rw [mul_zero] at hl
  refine hl.congr fun i => ?_
  simpa only [one_mul] using (h.equation i 1).symm

theorem attainable_speed (h : Abrupt g C n w) (hU : (U : Filter ℕ) ≤ atTop)
    (x : ℝ × ℝ) (hx : x ∈ attainable (U:Filter ℕ) C P) : |x.1| ≤ g.speed := by
  by_contra! h'
  obtain ⟨δ,hd,hδ⟩ := exists_between (show (0:ℝ) < min (1/200) (|x.1|/g.speed-1)
    by rw [lt_min_iff,sub_pos,lt_div_iff₀ g.speed_pos,one_mul]; exact ⟨by norm_num,h'⟩)
  obtain ⟨hd',hd''⟩ := lt_min_iff.mp hδ
  let v := (1+δ)*g.speed
  have hv : 0 < v := by unfold v; have := g.speed_pos; positivity
  have he : 0 < |x.1|/v-1 := by
    rw [sub_pos,lt_div_iff₀ hv,one_mul]
    exact (lt_div_iff₀ g.speed_pos).mp (by linarith only [hd''])
  let L := (x.2+1)/(|x.1|/v-1)
  have hl : 0 ≤ L := by unfold L; have := nonneg hx; positivity
  have hu : ∀ᶠ i in (U : Filter ℕ), Bounds (C i) v L := by
    filter_upwards [((h.high δ hd hd').eventually (eventually_ge_atTop L)).filter_mono hU]
      with i hi
    refine ⟨h.interior i hd.le hd'.le,?_⟩
    rw [show v = (1+δ)*g.speed from rfl,h.equation]
    exact hi.trans (le_mul_of_one_le_left (hl.trans hi) (le_add_of_nonneg_right g.s_pos.le))
  have h₁ := coercive hv hl hu hx
  rw [max_eq_right he.le,show L*(|x.1|/v-1) = x.2+1 from div_mul_cancel₀ _ he.ne'] at h₁
  linarith

theorem estimates (h : Abrupt g C n w) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Abrupt g (C ∘ φ) (n ∘ φ) (w ∘ φ) ∧ Estimates g (C ∘ φ) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U:Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hs : Spacing 400000 4800000 := ⟨by decide,by decide⟩
  obtain ⟨φ,hφ,h₀⟩ := subsequence hU hs (h.attainable_speed hU)
  exact ⟨φ,hφ,h.reindex hφ,h₀⟩

theorem second_frame (h : Abrupt g C n w) :
    ∀ᶠ i in atTop, ∀ (m : ℕ), 0 < m → ∀ c : Setup, c.Λ = (C i).Λ →
      c.f = (C i).f.mul m → FrameAt g c := by
  filter_upwards [h.fine.eventually (eventually_ge_atTop (1000000/g.s))] with i hi m hm c hΛ hf
  have hw := h.admissible i
  refine frameAt (hw.mul hm) ?_ ?_
  · rw [hf,h.frame,hΛ,frame_mul _ g.params hw hm]
  rw [Nat.cast_mul,mul_assoc]
  exact hi.trans (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) hw.positive.le)
    (by exact_mod_cast hm))

end Abrupt

end
end KPZ.SelectedPaths
