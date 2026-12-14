module

public import KPZ.Road.Box

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

def Reach (Λ : ℕ) (f : Frame) (B : ℝ) (j : ℤ) (m : ℕ) : Prop :=
  ∃ p : Piece f j m, (∀ ω, p.site ω j = ⌊f.slope*j⌋) ∧
    (∀ ω, p.site ω (j+m) = ⌊f.slope*((j+m:ℤ):ℝ)⌋) ∧
    p.mean Λ ≤ B*((m:ℝ)*(tau Λ:ℝ))

variable {Λ n m k R d M : ℕ} {s w B ε : ℝ} {j : ℤ} {f : Frame}

theorem Reach.add (h : Reach Λ f B j m) (h' : Reach Λ f B (j+m) k) :
    Reach Λ f B j (m+k) := by
  obtain ⟨p,hp₀,hp₁,hp⟩ := h
  obtain ⟨q,hq₀,hq₁,hq⟩ := h'
  have he (ω) := (hp₁ ω).trans (hq₀ ω).symm
  refine ⟨p.join q he,fun ω => ?_,fun ω => ?_,?_⟩
  · rw [p.join_left q he _ (by omega),hp₀]
  · rw [p.join_right q he _ (by omega),Nat.cast_add,← add_assoc,hq₁]
  · rw [p.mean_join,Nat.cast_add]
    linarith

theorem Reach.assemble (hd : 0 < d) (h : ∀ k, d ≤ k → k ≤ 2*d → ∀ i, Reach Λ f B i (k*Λ^10))
    (hm : d ≤ m) (j : ℤ) : Reach Λ f B j (m*Λ^10) := by
  induction m using Nat.strong_induction_on generalizing j with
  | ind m ih =>
    rcases le_or_gt m (2*d) with hu|hu
    · exact h _ hm hu j
    rw [show m*Λ^10 = d*Λ^10 + (m-d)*Λ^10 by rw [← Nat.add_mul,Nat.add_sub_of_le hm]]
    exact (h d le_rfl (by omega) j).add (ih (m-d) (by omega) (by omega) _)

theorem Reach.price (hΛ : 0 < Λ) (hs : Parameters s M) (ha : Admissible M n w)
    (h : Reach Λ (frame Λ s n w) B 0 (frame Λ s n w).layers) :
    Road.price Λ s n w ≤ B*(n*(1+s)) := by
  let f := frame Λ s n w
  obtain ⟨p,hp,hq,hm⟩ := h
  have hw := frame_winds hΛ hs ha
  have he : ∀ ω, p.site ω f.layers = p.site (shift f.period ω) 0 + f.drift := by
    intro ω
    simpa [hp,f,hw] using hq ω
  have hl := frame_layers_pos hΛ hs ha
  apply (price_le hΛ (p.periodize hl hw he)).trans
  rw [p.periodize_mean,← frame_duration hΛ hs ha]
  exact hm

theorem time_layers (hΛ : 0 < Λ) (m : ℕ) :
    (↑(m*Λ^10):ℝ) * (tau Λ:ℝ) = m := by
  rw [Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_comm ((Λ:ℝ)^10),tau_mul hΛ,mul_one]

theorem piece_speed (hΛ : 0 < Λ) (hs : Parameters s M) (ha : Admissible M n w) (m : ℕ) :
    |(frame Λ s n w).slope| * (↑(m*Λ^10):ℝ) ≤ w*(1-s)*m := by
  have H := ha.positive
  have hp := hs.positive
  have hn : 0 < 1-s := by linarith [hs.small]
  have ht := tau_real_pos hΛ
  simp only [frame,abs_of_pos (show 0 < w*(1-s)/(1+s)*(tau Λ:ℝ) by positivity)]
  rw [mul_assoc,mul_comm (tau Λ:ℝ),time_layers hΛ]
  exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by linarith)) (Nat.cast_nonneg _)

theorem piece_displacement (hΛ : 0 < Λ) (hs : Parameters s M) (ha : Admissible M n w)
    (hm : 1 ≤ w*s*m) (j : ℤ) :
    let f := frame Λ s n w
    let x := ⌊f.slope*j⌋
    let y := ⌊f.slope*((j+↑(m*Λ^10):ℤ):ℝ)⌋
    |((y-x:ℤ):ℝ)| ≤ w*m := by
  let c := (frame Λ s n w).slope
  have hv : |c * (↑(m*Λ^10):ℝ)| ≤ w*(1-s)*m := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m*Λ^10))]
    exact piece_speed hΛ hs ha _
  dsimp only
  rw [Int.cast_add,Int.cast_natCast,Int.cast_sub,abs_le]
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  constructor <;> linarith [Int.floor_le (c*j),Int.lt_floor_add_one (c*j),
    Int.floor_le (c*((j:ℝ)+(↑(m*Λ^10):ℝ))),Int.lt_floor_add_one (c*((j:ℝ)+(↑(m*Λ^10):ℝ)))]

def GoodBox (Λ : ℕ) (s : ℝ) (n : ℕ) (w ε : ℝ) (m : ℕ) : Prop :=
  ∃ R : ℕ, m ≤ R ∧ (R:ℝ)+1+m ≤ n*w*s/1000 ∧
    ∀ x : ℤ, |(x:ℝ)| ≤ w*m → m*(Penalty.shape Λ w-ε) ≤ bridgeMean Λ (m*Λ^10) R x

theorem GoodBox.reach (hΛ : 0 < Λ) (hs : Parameters s M) (ha : Admissible M n w)
    (hm : m ≤ 2*n) (hsm : 1 ≤ w*s*m) (hg : GoodBox Λ s n w ε m) (j : ℤ) :
    Reach Λ (frame Λ s n w) (Penalty.deficit Λ w + ε) j (m*Λ^10) := by
  obtain ⟨R,hR,hr,hb⟩ := hg
  let f := frame Λ s n w
  let a := ⌊f.slope*j⌋
  let b := ⌊f.slope*((j+↑(m*Λ^10):ℤ):ℝ)⌋
  have hj : |((b-a:ℤ):ℝ)| ≤ w*m := piece_displacement hΛ hs ha hsm j
  have hw : w ≤ 1 := by linarith [ha.upper]
  have hx : (b-a).natAbs ≤ m := abs_cast_iff.mp (hj.trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hw))
  have hr' : (R:ℝ)+1+|f.slope| * (↑(m*Λ^10):ℝ) ≤ f.radius := by
    have hs' : w*(1-s) ≤ 1 := (mul_le_of_le_one_right ha.positive.le
      (sub_le_self _ hs.positive.le)).trans hw
    exact (add_le_add le_rfl ((piece_speed hΛ hs ha m).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hs'))).trans hr
  have fit : BoxFits f j a (m*Λ^10) R := by
    refine ⟨?_,hr',?_,hr'.trans ?_⟩
    · unfold a
      rw [abs_le]
      constructor <;> linarith [Int.floor_le (f.slope*j),Int.lt_floor_add_one (f.slope*j)]
    · change (↑(m*Λ^10):ℝ) ≤ 10*(n*(Λ:ℝ)^10)
      rw [Nat.cast_mul,Nat.cast_pow,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show m ≤ 10*n by omega)
    · change (n:ℝ)*w*s/1000 ≤ 10*(n*w)
      have he := mul_le_mul_of_nonneg_left hs.small.le
        (mul_nonneg (Nat.cast_nonneg n) ha.positive.le)
      linarith [mul_nonneg (Nat.cast_nonneg n) ha.positive.le]
  have hx' : (b-a).natAbs ≤ m*Λ^10 := hx.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hx'' := hx.trans hR
  refine ⟨fit.path Λ hx' hx'',fun ω => (fit.path_endpoints Λ hx' hx'' ω).1,fun ω => ?_,?_⟩
  · rw [(fit.path_endpoints Λ hx' hx'' ω).2,add_sub_cancel]
  · rw [fit.path_mean,mul_assoc,mul_comm (tau Λ:ℝ),time_layers hΛ,Penalty.deficit]
    linarith [hb (b-a) hj]

theorem price_of_boxes (hΛ : 0 < Λ) (hs : Parameters s M) (ha : Admissible M n w)
    (hε : 0 < ε) (hd : 0 < d) (hn : d ≤ n) (hds : 1 ≤ w*s*d)
    (hb : ∀ m, d ≤ m → m ≤ 2*d → GoodBox Λ s n w (ε/2) m) :
    price Λ s n w ≤ n*(1+s)*Penalty.deficit Λ w + ε*n := by
  obtain ⟨r,hr⟩ := hs.divisible ha.time
  have he : (frame Λ s n w).layers = (n+r)*Λ^10 := by
    rw [← Nat.cast_inj (R := ℝ),frame_layers Λ hs ha,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,hr]
    ring
  have h : Reach Λ (frame Λ s n w) (Penalty.deficit Λ w + ε/2) 0
      (frame Λ s n w).layers := by
    rw [he]
    apply Reach.assemble hd _ (hn.trans (Nat.le_add_right _ _))
    intro m h₁ h₂ i
    exact (hb _ h₁ h₂).reach hΛ hs ha (by omega)
      (hds.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₁)
        (mul_nonneg ha.positive.le hs.positive.le))) i
  apply (h.price hΛ hs ha).trans
  have hsn : s ≤ 1 := by linarith [hs.small]
  linarith [mul_le_mul_of_nonneg_left hsn (mul_nonneg hε.le (Nat.cast_nonneg n))]

end
end KPZ.Road
