module

public import KPZ.Slow.Scales
public import KPZ.Trace.Origin

@[expose] public section

namespace KPZ.SlowIntervals

open MeasureTheory Set Filter Penalty Road Local Junction Tests Activation Trials Access
open scoped Classical
noncomputable section

variable {c : Setup} {J P T B t R r Q m N i : ℕ} {z x : Point} {ω : Inputs}
  {k : ℤ} {H p A v u L ε : ℝ} {Z : Finset Point} {S : Set Point} {G D : Inputs → ℝ}
variable {Y : Inputs → ℤ → ℤ} {start₀ a j d : ℕ} {F : ℕ → ℝ} {b δ : ℝ}
variable {K M : ℕ} {f : Filter ℕ} {C : ℕ → Setup} {η : ℝ}
variable {X : ℕ → Inputs → ℤ → ℤ} {W : ℕ → ℝ} {U : Ultrafilter ℕ} {κ κ₀ : ℝ}

/-- Uniform bounds for the defect of both routes around a block of trials. -/
def Enclosed (f : Filter ℕ) (C : ℕ → Setup) (X : ℕ → Inputs → ℤ → ℤ) (W : ℕ → ℝ) :=
  ∀ R Q : ℕ, ∀ s > (0:ℝ), ∃ L : ℝ, ∀ᶠ n in f, ∀ T B t : ℕ,
    0 < B → T = t+16*B → T ≤ Q*B → (T:ℝ) ≤ s*W n → HasWindows (C n) (X n) T B t R L

theorem no_slow (hs : Spacing J P) (hκ : 0 < κ)
    (h₀ : Hull.Supports (U:Filter ℕ) C P κ κ₀)
    (h : Trace.Later (U:Filter ℕ) C X W) (hw : Enclosed (U:Filter ℕ) C X W)
    (ht : 0 < T) :
    Trace.NoSlow (U:Filter ℕ) C P X (fun n => (C n).saving P T) W := by
  intro K hK b hb hx s hS ε hε η hη
  obtain ⟨start₀,hx₀⟩ := h.usable
  obtain ⟨d,hd,hreg⟩ := Panels.regulation hs hκ h₀ start₀ 1
  obtain ⟨v,hv,hi⟩ := interior hb hx
  obtain ⟨R,hR,hr⟩ := conditional_success hs ht (show 0 < K+2 by omega)
    (hb.trans hv).le hi
  have hR' : v ≤ R := by linarith only [hR]
  obtain ⟨Q,hQ,hq⟩ := scales hs hK hv hR'
  obtain ⟨L,hL⟩ := hw R Q (K*s) (by positivity)
  obtain ⟨p,hp,hmiss⟩ := missed_bound R Q d hQ (show 0 < ε/4 by positivity)
  obtain ⟨H,hH,hcost⟩ := costly_rare P hp
  let A := 2*(d:ℝ)/(ε/4)
  have hA : 0 < A := by unfold A; positivity
  have hd' : 2*d ≤ A*(ε/4) := (div_mul_cancel₀ _ (by positivity : ε/4 ≠ 0)).symm.le
  obtain ⟨u,hu⟩ := hq H hH A hA
  obtain ⟨δ,hδ,htrial⟩ := hr u
  obtain ⟨r₀,hr₀⟩ := htrial p hp
  have ht' := (rate_small R Q L).comp tendsto_natCast_atTop_atTop
  have hh := ht'.eventually (ge_mem_nhds (show (0:ℝ) < ε*η/32 by positivity))
  obtain ⟨r₁,hr₁⟩ := eventually_atTop.mp (hu.and hh)
  refine ⟨δ,hδ,max r₀ r₁,?_⟩
  filter_upwards [hx₀ (η/4) (by positivity),hreg,hL,hr₀] with n hX hn hln htn r _ hA' hW hf
  obtain ⟨⟨B,t,hs',h₁,h₂⟩,hsmall⟩ := hr₁ r ((le_max_right _ _).trans hA')
  have hm := hmiss (C n) P (K*r) B t r v u H hs'.radius hs'.bin_le hs'.aspect hs'.time_le
    hR' (hcost _ B hs'.bin_pos) (htn r ((le_max_left _ _).trans hA') hf _ h₁ h₂)
  have h₂' : ((K*r:ℕ):ℝ) ≤ K*s*W n := by
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)
  have he := hln _ _ _ hs'.bin_pos hs'.duration hs'.aspect h₂'
  exact hs'.probability he hε hη hsmall hd' hX hn hm

theorem later_trace (hs : Spacing J P) (hκ : 0 < κ)
    (h₀ : Hull.Supports (U:Filter ℕ) C P κ κ₀)
    (h : Trace.Later (U:Filter ℕ) C X W) (hw : Enclosed (U:Filter ℕ) C X W) :
    (∀ d, Trace.SmallTail (U:Filter ℕ) (fun n => inputs (C n).Λ)
      (fun n => (C n).saving P (Panels.radius P)) (Trace.traced C X d)) ∧
      (0,0) ∈ Hull.attainable (U:Filter ℕ) C P := by
  have ht : 0 < Panels.radius P := by unfold Panels.radius margin; omega
  have hn := no_slow hs hκ h₀ h hw ht
  exact ⟨h.small_tail hs hκ h₀ ht hn,h.origin hs hκ h₀ hn⟩

end
end KPZ.SlowIntervals
