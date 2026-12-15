module

public import KPZ.SelectedPaths.Frequency

@[expose] public section

namespace KPZ.SelectedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω : Inputs} {u M a ε δ H p K : ℝ}
  {U : Ultrafilter ℕ} {C : ℕ → Setup}

variable {B E d : ℝ} {W : Inputs → ℝ}

def Witness (c : Setup) (B M E : ℝ) (W : Inputs → ℝ) : Set Inputs :=
  {ω | ∃ a b r w, Walk c.Λ ω.1 a b r w ∧ (∀ v ∈ a::w, v ∈ box c B) ∧
    defect c.Λ a b r ω.1 ≤ W ω ∧
    ∃ x ∈ a::w, ∃ y ∈ a::w, x.height < y.height ∧
      E ≤ |space c y-space c x| - M*(time c y-time c x)}

theorem Witness.mono {B' E' : ℝ} (hb : B ≤ B') (he : E' ≤ E) :
    Witness c B M E W ⊆ Witness c B' M E' W := by
  rintro ω ⟨a,b,r,w,hw,hs,hq,x,hx,y,hy,ht,hv⟩
  exact ⟨a,b,r,w,hw,fun v h => ⟨(hs v h).1.trans hb,(hs v h).2.trans hb⟩,
    hq,x,hx,y,hy,ht,he.trans hv⟩

private theorem reflects (c : Setup) :
    ∀ᵐ ω ∂inputs c.Λ, ∀ {a b : Vertex} {d B : ℝ}, Trip c ω (box c B) a b d →
      Trip c (Road.flip ω) (box c B) a.flip b.flip d := by
  have hr : ∀ᵐ z ∂world c.Λ, ∀ v, correction c.Λ v (reflect z) = correction c.Λ v.flip z :=
    ae_all_iff.mpr fun _ => correction_reflect _ _
  filter_upwards [(Road.bits_law c.Λ).quasiMeasurePreserving.ae hr] with ω h a b d B ht
  obtain ⟨r,w,hw,hs,hd⟩ := ht
  refine ⟨r,_,hw.flip,?_,?_⟩
  · intro v hv
    rw [← List.map_cons] at hv
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hv
    simpa only [box,Set.mem_ofPred_eq,time,space,Vertex.flip_position,Vertex.flip_height,
      Int.cast_neg,neg_div,abs_neg] using hs v hv'
  change defect _ _ _ _ (reflect ω.1) ≤ d
  simpa only [defect,charge,duration,Vertex.flip_height,h,unflip] using hd

theorem cover (hB : B ≤ (T:ℝ)/2) (hE : 16*(δ*T) ≤ E) (c : Setup) (M d : ℝ)
    (W : Inputs → ℝ) :
    Witness c B M E W ≤ᵐ[inputs c.Λ] {ω | d < W ω} ∪
      ({ω | Rapid c ((T:ℝ)/2) M (δ*T) d ω} ∪
       {ω | Rapid c ((T:ℝ)/2) M (δ*T) d (Road.flip ω)}) := by
  filter_upwards [positive_ae c,reflects c] with ω hp hr hw
  by_cases hd : d < W ω
  · exact Or.inl hd
  apply Or.inr
  obtain ⟨a,b,r,w,hw,hs,hq,x,hx,y,hy,ht,he⟩ := Witness.mono hB hE hw
  have hf := (Trip.part hw hs hp hx hy ht).mono (Set.Subset.refl _) (hq.trans (le_of_not_gt hd))
  rcases le_total (space c x) (space c y) with hxy|hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at he
    exact Or.inl ⟨x,y,hf,by unfold offset; linarith only [he]⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hyx)] at he
  apply Or.inr
  refine ⟨x.flip,y.flip,hr hf,?_⟩
  have hflip (v : Vertex) : space c v.flip = -space c v := by
    rw [space,space,Vertex.flip_position,Int.cast_neg,neg_div]
  unfold offset
  rw [hflip,hflip,show time c y.flip = time c y by rw [time,time,Vertex.flip_height],
    show time c x.flip = time c x by rw [time,time,Vertex.flip_height]]
  linarith only [he]

theorem witness_bound (hs : Spacing J P)
    (hm : ∀ x ∈ attainable (U:Filter ℕ) C P, |x.1| ≤ M) (hM : M ≤ 2)
    (hH : 0 < H) (he : 0 < ε) (hp : 0 < p) (R : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ), ∀ W : Inputs → ℝ,
      Integrable W (inputs (C n).Λ) → (∀ᵐ ω ∂inputs (C n).Λ, 0 ≤ W ω) →
      (∫ ω, W ω ∂inputs (C n).Λ) ≤ H*m*(C n).β →
      (inputs (C n).Λ).real (Witness (C n) (R*m) M (ε*m) W) ≤ p := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (2*R))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hN
  have hN' : 0 < N := by exact_mod_cast (show (0:ℝ)<N by linarith)
  let δ := min (1/16) (ε/(16*N))
  have hd : 0 < δ := by unfold δ; positivity
  let K := H/(p/3)
  have hK : 0 < K := by unfold K; positivity
  have ht : Tendsto (fun m : ℕ => N*m) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun _ => Nat.le_mul_of_pos_left _ hN') tendsto_id
  filter_upwards [ht.eventually (rapid_bound hs hm hM hd (min_le_left _ _) hK
    (show 0 < p/3 by positivity)),eventually_gt_atTop 0] with m h₃ hm'
  have hB : R*m ≤ (↑(N*m):ℝ)/2 := by
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right h₂.le (Nat.cast_nonneg (α := ℝ) m)]
  have hE : 16*(δ*(↑(N*m):ℝ)) ≤ ε*m := by
    have h : δ*(16*N) ≤ ε :=
      (le_div_iff₀ (by positivity : (0:ℝ) < 16*N)).mp (min_le_right _ _)
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) m)]
  filter_upwards [h₃] with n hn W hi hw he'
  let d := (C n).β*(K*(↑(N*m):ℝ))
  have hb : 0 < (C n).β := (C n).positive
  have hh : 0 < d := by unfold d; positivity
  have hl : (inputs (C n).Λ).real {ω | d < W ω} ≤ p/3 := by
    apply le_trans (b := (inputs (C n).Λ).real {ω | d ≤ W ω})
    · exact measureReal_mono (fun ω h => show d ≤ W ω from le_of_lt h) (measure_ne_top _ _)
    apply (mul_le_mul_iff_right₀ hh).mp
    apply (mul_meas_ge_le_integral_of_nonneg hw hi _).trans
    apply he'.trans
    calc
      H*m*(C n).β ≤ H*(↑(N*m):ℝ)*(C n).β := by gcongr; exact Nat.le_mul_of_pos_left _ hN'
      _ = _ := by
        have h : K*(p/3) = H := div_mul_cancel₀ _ (by positivity)
        unfold d
        rw [← h]
        ring
  have hf : (inputs (C n).Λ).real
      {ω | Rapid (C n) ((↑(N*m):ℝ)/2) M (δ*(↑(N*m):ℝ)) d (Road.flip ω)} ≤ p/3 :=
    (ENNReal.toReal_mono (measure_ne_top _ _)
      ((flip_law (C n).Λ).measure_preimage_le
        {ω | Rapid (C n) ((↑(N*m):ℝ)/2) M (δ*(↑(N*m):ℝ)) d ω})).trans hn
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (cover hB hE (C n) M d W))).trans
  apply (measureReal_union_le _ _).trans
  exact (add_le_add hl ((measureReal_union_le _ _).trans (add_le_add hn hf))).trans_eq (by ring)

end
end KPZ.SelectedPaths
