module

public import KPZ.Response.BandStep
public import KPZ.Range.Theorem

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

def panel (S : Set ℝ) (u : ℝ) (s : ℝ≥0) (c : ℤ) (D E : ℝ) (y : Input) :=
  ∀ a ∈ S, ∀ b ∈ S, u ≤ a → a < b → b ≤ u+s →
    ∀ x : ℤ, |(x:ℝ)-c| ≤ D*spatialWidth s → ∀ B w, Path (read y a b B) x w →
      earned a b w + bill (1/2) s (disp w)/2 ≤ E

def precise (S : Set ℝ) (u : ℝ) (s : ℝ≥0) (c : ℤ) (D E : ℝ) (y : Input) :=
  ∀ a ∈ S, ∀ b ∈ S, u ≤ a → a < b → b ≤ u+s →
    ∀ x : ℤ, |(x:ℝ)-c| ≤ D*spatialWidth s → ∀ B w, Path (read y a b B) x w →
      earned a b w + bill (1/2) (b-a) (disp w)/2 ≤ E

variable {S : Set ℝ} {s : ℝ≥0} {u a b C p r E D : ℝ} {x c : ℤ}
    {ω : Slice} {y : Input} {B : Box} {w : List Move}

theorem cone_half : Cone (1/2) := ⟨by norm_num,by norm_num⟩

private theorem score_lower (h : FiniteDepth ω x) (hw : Path (ω B) x w) :
    ∃ k : ℕ, passageScore x (endpoint x w) ω = ↑k ∧ score w ≤ k := by
  have he := (fromSite_score (j := endpoint x w) (k := score w) h).mp
    ⟨B,w,hw,by rw [endpoint_disp]; ring,le_rfl⟩
  cases hs : passageScore x (endpoint x w) ω using WithBot.recBotCoe with
  | bot =>
    rw [hs] at he
    exact (WithBot.not_coe_le_bot _ he).elim
  | coe k =>
    rw [hs] at he
    exact ⟨k,rfl,WithBot.coe_le_coe.mp he⟩

private theorem earned_le {U : ℝ} (h : FiniteDepth (read y a b) x)
    (hw : Path (read y a b B) x w) (hab : a < b)
    (he : Estimate (1/2) (1/2) (duration (a-u) (b-u)) U E (x-c) (endpoint x w-c)
      (timeShift u (spaceMap (Equiv.addRight c) (timeline y)) (a-u,b-u))) :
    earned a b w + bill (1/2) (b-a) (disp w)/2 ≤ E := by
  obtain ⟨k,hk,hk'⟩ := score_lower h hw
  simp only [timeShift,spaceMap,timeline,sub_add_cancel] at he
  have h₀ : passageScore (x-c) (endpoint x w-c)
      (relabel (Equiv.addRight c) (read y a b)) = ↑k := by
    rwa [score_shift,sub_add_cancel,sub_add_cancel]
  have hl := he.lower (h₀.symm ▸ WithBot.coe_ne_bot)
  have hh : ((endpoint x w-c:ℤ):ℝ) - ((x-c:ℤ):ℝ) = (disp w:ℝ) := by
    rw [endpoint_disp]
    push_cast
    ring
  rw [Q0,score0_eq h₀,hh,span (sub_le_sub hab.le le_rfl),
    show b-u-(a-u) = b-a by ring] at hl
  unfold earned
  linarith only [hl,show (score w:ℝ) ≤ k from Nat.cast_le.mpr hk']

theorem depth_ae (hS : S.Countable) :
    ∀ᵐ y ∂law, ∀ a ∈ S, ∀ b ∈ S, ∀ x, FiniteDepth (read y a b) x :=
  (ae_ball_iff hS).mpr fun a _ => (ae_ball_iff hS).mpr fun b _ =>
    (read_law a b).quasiMeasurePreserving.ae (finite_depth _)

/-- Simultaneous cost and displacement control for every prescribed
countable family of cuts in one translated panel. -/
theorem precise_bound (hD : 0 ≤ D) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ S : Set ℝ, S.Countable → ∀ s : ℝ≥0, 1 ≤ s →
      ∀ r : ℝ, 1 ≤ r → ∀ u c, Except law (C*exp (-r))
        (precise S u s c D (C*r^p*beta s)) := by
  obtain ⟨C,p,hC,hp,hh⟩ := master Range.estimates cone_half
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  obtain ⟨K,hK,hk⟩ := cost_scale_bound beta_growth (zero_lt_one.trans_le hp)
  have hC' := zero_lt_one.trans_le hC
  let F := max C (C*(3+D+0)^p*K)
  refine ⟨F,p,hC.trans (le_max_left _ _),hp,?_⟩
  intro S hS s hs r hr u c
  let S' := (fun z => z-u) '' S
  have hs' := zero_lt_one.trans_le hs
  have hμ := (timeShift_law u).comp ((spaceMap_law (Equiv.addRight c)).comp timeline_law)
  have he := (hh S' (hS.image _) s hs r hr).pull hμ
  refine (he.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)).eventually ?_
  filter_upwards [depth_ae hS] with y hy h a ha b hb hu hab ht x hx B w hw
  have hs₀ : Slab S' s (a-u) (b-u) :=
    ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,by linarith [s.coe_nonneg],by linarith,by linarith⟩
  have hx' : Near s (D*r^(0:ℝ)) (x-c) := by simpa [Near] using hx
  have hf := regional (i := x-c) (o := endpoint x w-c) hs₀ hs' hr hD
    (le_refl 0) h (Or.inl hx')
  have hg := earned_le (hy a ha b hb x) hw hab hf
  refine hg.trans ((mul_le_mul_of_nonneg_left
    (hk _ _ hs (spanScale_one _ _) (hs₀.bound hs) _ hr) (by positivity)).trans ?_)
  have hr' := zero_lt_one.trans_le hr
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (beta_pos _).le

theorem panel_bound (hD : 0 ≤ D) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ S : Set ℝ, S.Countable → ∀ s : ℝ≥0, 1 ≤ s →
      ∀ r : ℝ, 1 ≤ r → ∀ u c, Except law (C*exp (-r))
        (panel S u s c D (C*r^p*beta s)) := by
  obtain ⟨C,p,hC,hp,h⟩ := precise_bound hD
  refine ⟨C,p,hC,hp,?_⟩
  intro S hS s hs r hr u c
  refine (h S hS s hs r hr u c).imp ?_
  intro _ he a ha b hb hu hab ht x hx B w hw
  have hd := cone_half.bill_decreasing (sub_pos.mpr hab) (show b-a ≤ s by linarith) (disp w)
  exact (add_le_add le_rfl (div_le_div_of_nonneg_right hd (by norm_num))).trans
    (he a ha b hb hu hab ht x hx B w hw)

end Band

end Coordinates

end Response

end
end KPZ
