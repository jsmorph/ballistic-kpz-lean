module

public import KPZ.Geodesics.Regular

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

open Real Intrinsic Intervals Calibration Fields
open Comparison Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {W A : ℕ → ℝ} {k l : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T J : ℝ≥0}
  {i j m o : ℤ} {n : ℕ} {ρ : Timeline}
  {K : ℕ} {w α : ℝ}

def radius (K : ℕ) (B : ℝ) := 1+(K:ℝ)*K+K*B

def horizon (K n : ℕ) : ℝ≥0 := K*n

theorem horizon_cast (K n : ℕ) : (horizon K n:ℝ) = K*(n:ℝ) := by simp [horizon]

theorem radius_one (hB : 1 ≤ B) (K : ℕ) : 1 ≤ radius K B := by
  have := zero_lt_one.trans_le hB
  unfold radius
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

structure Model (K : ℕ) (B R C p r L : ℝ) where
  n : ℕ
  w : ℝ
  amplitude : ℝ
  law : Units n w amplitude B
  width : spatialWidth n ≤ B*w
  clocks : Timeline
  regular : Regular (horizon K n) (radius K B) R C p r L clocks

def Model.field (m : Model K B R C p r L) := Intrinsic.field m.n m.w m.amplitude m.clocks

structure Approaches {ι : Type*} (l : Filter ι) (m : ι → Model K B R C p r L)
    (F : Passage) : Prop where
  diverges : Tendsto (fun i => (m i).n) l atTop
  uniform : Tendsto (fun i => (m i).field) l (𝓝 F)

theorem Approaches.mono {ι : Type*} {u v : Filter ι} {X : ι → Model K B R C p r L}
    (h : Approaches u X F) (hu : v ≤ u) : Approaches v X F :=
  ⟨h.diverges.mono_left hu,h.uniform.mono_left hu⟩

structure Approximation (K : ℕ) (B : ℝ) (F : Passage) where
  R : ℝ
  C : ℝ
  p : ℝ
  r : ℝ
  L : ℝ
  radius : 1 ≤ R
  constant : 1 ≤ C
  power : 1 ≤ p
  tail : 1 ≤ r
  models : ℕ → Model K B R C p r L
  tends : Approaches atTop models F

structure Scales (W A : ℕ → ℝ) (B : ℝ) : Prop where
  factor : 1 ≤ B
  eventually : ∀ᶠ n in atTop, Units n (W n) (A n) B ∧ spatialWidth n ≤ B*W n

theorem pressure : Scales (fun n => spatialWidth n) (fun n => beta n) 1 := by
  refine ⟨le_rfl,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact ⟨⟨hn,spatialWidth_pos (by exact_mod_cast hn),beta_pos _,by simp,by simp⟩,by simp⟩

theorem approximation (h : Hypotheses) (hs : Scales W A B) (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν)) (hK : 1 ≤ K) :
    ∀ᵐ F ∂(ν : Measure Passage), Nonempty (Approximation K B F) := by
  obtain ⟨C,p,H,G,J,Y,hC,hp,hH,hG,hJ,hY,hh⟩ := regular h (radius_one hs.factor K)
  let P (r : ℝ) (n : ℕ) (ρ : Timeline) :=
    Units n (W n) (A n) B ∧ spatialWidth n ≤ B*W n ∧
      Regular (horizon K n) (radius K B) (H*r^G) C p r (J*(r+log (2+radius K B))^Y) ρ
  have hv (r : ℝ) (hr : 1 ≤ r) : ∀ᶠ n in atTop, Except process (C*exp (-r)) (P r n) := by
    filter_upwards [hs.eventually] with n hn
    have h₀ : 1 ≤ horizon K n := one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hK) (by exact_mod_cast hn.1.time)
    exact (hh _ h₀ r hr).imp fun _ he => ⟨hn.1,hn.2,he⟩
  filter_upwards [samples_ae hk hf P (zero_le_one.trans hC) hv] with F h₀
  obtain ⟨r,hr,l,ω,hl,hw,hv⟩ := h₀
  exact ⟨⟨H*r^G,C,p,r,J*(r+log (2+radius K B))^Y,
    one_le_mul_of_one_le_of_one_le hH (one_le_rpow hr (zero_le_one.trans hG)),hC,hp,hr,
    fun j => ⟨l j,W (l j),A (l j),(hw j).1,(hw j).2.1,ω j,(hw j).2.2⟩,⟨hl,hv⟩⟩⟩

def Supported (B : ℝ) (F : Passage) := ∀ K : ℕ, 1 ≤ K → Nonempty (Approximation K B F)

theorem supported (h : Hypotheses) (hs : Scales W A B) (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν)) :
    ∀ᵐ F ∂(ν : Measure Passage), Supported B F :=
  ae_all_iff.mpr fun _ => ae_all_iff.mpr (approximation h hs hk hf)

end
end KPZ.Geodesics
