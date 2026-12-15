module

public import KPZ.Geodesics.Free.Bound

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

namespace Free

open Real Intrinsic Intervals Calibration Fields
open Comparison Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {W A : ℕ → ℝ} {k l : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T J : ℝ≥0}
  {i j m o : ℤ} {n : ℕ} {ρ : Timeline}
  {K : ℕ} {w α : ℝ}
  {ι : Type*} {l₀ : Filter ι} {X : ι → Model K B R C p r L}
  {η E : ℝ}

theorem Growth.bound [l₀.NeBot] (hg : Growth c η) (hh : Hypotheses)
    (h : Approaches l₀ X F) (hB : 1 ≤ B) (hr : 1 ≤ r) (hG : 1 ≤ G)
    (ha : ∀ j, (X j).amplitude ≤ B*beta (X j).n)
    (hm : ∀ j, Master (1/2) (1/2) G M gridTimes (horizon K (X j).n) r (X j).clocks)
    (hi : Interior K s t x x) (y : ℝ) :
    fieldAt F s t hi.forward x y + decay (ratio K B) c η * |y-x|^(1+η) ≤
      ratio K B*(c/2+G*(level K B r)^M) := by
  have he := hg.exponent
  have hu := ((h.site hB y).sub (h.site hB x)).abs.rpow_const (p := 1+η)
    (.inr (by positivity))
  refine le_of_tendsto ((h.read hB hi.forward x y).add (hu.const_mul _)) ?_
  have ht := h.duration hi.forward
  filter_upwards [h.compact hB hi,slow hh h hB ha hi y,ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (G*level K B r)] with j hc hz ht hl
  have h₀ := bounds hi.size hB (ha j) hc
  have h₁ := estimate hi.size hc (hm j) (by exact_mod_cast ht) ((X j).site y)
  have h₂ := h₁.lower (h₁.truePath (by
    rwa [abs_div,abs_of_pos (NNReal.coe_pos.mpr hc.duration_pos),
      div_le_iff₀ (NNReal.coe_pos.mpr hc.duration_pos)] at hz) hl)
  have h₃ := zero_le_one.trans hG
  have h₄ : 0 ≤ level K B r := by
    have h₅ := log_two_add (zero_le_one.trans (radius_one hB K))
    unfold level
    linarith
  simp only [Model.position,← sub_div]
  exact hg.upper (ratio_pos K hB) (X j).law.width (X j).law.amplitude hc.duration_pos
    h₀.width h₀.amplitude h₀.lower (by positivity : 0 ≤ G*(level K B r)^M) hz h₂

def CoerciveOn (K : ℕ) (c η : ℝ) (F : Passage) :=
  ∃ R : ℝ, ∀ {s t x : ℝ}, ∀ h : Interior K s t x x, ∀ y : ℝ,
    fieldAt F s t h.forward x y ≤ R-c*|y-x|^(1+η)

theorem Growth.compact (hg : Growth c η) (hh : Hypotheses) (hs : Scales W A B)
    (ha : ∀ᶠ n in atTop, A n ≤ B*beta n)
    (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν)) (hK : 1 ≤ K) :
    ∀ᵐ F ∂(ν : Measure Passage), CoerciveOn K (decay (ratio K B) c η) η F := by
  obtain ⟨C,p,H,Z,J,Y,hC,_,_,_,_,_,hv⟩ := regular hh (radius_one hs.factor K)
  obtain ⟨G,M,hG,_,hm⟩ := master hh half (half_pos zero_lt_one) (by norm_num)
  let R (r : ℝ) := H*r^Z
  let L (r : ℝ) := J*(r+log (2+Geodesics.radius K B))^Y
  let P (r : ℝ) (n : ℕ) (ρ : Timeline) :=
    Units n (W n) (A n) B ∧ spatialWidth n ≤ B*W n ∧ A n ≤ B*beta n ∧
      Regular (horizon K n) (Geodesics.radius K B) (R r) C p r (L r) ρ ∧
      Master (1/2) (1/2) G M gridTimes (horizon K n) r ρ
  have hv' (r : ℝ) (hr : 1 ≤ r) :
      ∀ᶠ n in atTop, Except process ((C+G)*exp (-r)) (P r n) := by
    filter_upwards [hs.eventually,ha] with n hn hα
    have h₀ : 1 ≤ horizon K n := one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hK) (by exact_mod_cast hn.1.time)
    rw [add_mul]
    exact ((hv _ h₀ r hr).and (hm gridTimes countable_grid _ h₀ r hr)).imp
      fun _ he => ⟨hn.1,hn.2,hα,he⟩
  filter_upwards [samples_ae hk hf P (by linarith : 0 ≤ C+G) hv'] with F h₀
  obtain ⟨r,hr,l,ω,hl,hw,hv⟩ := h₀
  let X : ℕ → Model K B (R r) C p r (L r) :=
    fun j => ⟨l j,W (l j),A (l j),(hw j).1,(hw j).2.1,ω j,(hw j).2.2.2.1⟩
  have hx : Approaches atTop X F := ⟨hl,hv⟩
  refine ⟨ratio K B*(c/2+G*(level K B r)^M),fun {s t x} hi y => le_sub_iff_add_le.mpr ?_⟩
  exact hg.bound hh hx hs.factor hr hG (fun j => (hw j).2.2.1)
    (M := M) (fun j => (hw j).2.2.2.2) hi y

def Coercive (η : ℝ) (F : Passage) :=
  ∀ K : ℕ, 1 ≤ K → ∃ c : ℝ, 0 < c ∧ CoerciveOn K c η F

theorem coercive (hc : Fields.CenteredTail) (hs : Scales W A B)
    (ha : ∀ᶠ n in atTop, A n ≤ B*beta n)
    (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᵐ F ∂(ν : Measure Passage), Coercive η F := by
  have hh : Hypotheses := ⟨angular_contraction,hc,beta_growth,superlinear_loss⟩
  obtain ⟨c,η,hg⟩ := growth
  refine ⟨η,hg.exponent,ae_all_iff.mpr fun K => ae_all_iff.mpr fun hK => ?_⟩
  filter_upwards [hg.compact hh hs ha hk hf hK] with F h
  exact ⟨_,hg.decay_pos (ratio_pos K hs.factor),h⟩

end Free

end
end KPZ.Geodesics
