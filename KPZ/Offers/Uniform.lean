module

public import KPZ.Offers.Mesh

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

open Coordinates Coordinates.Annulus Band
open Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {T : Set ℝ} {J : Prizes} {s : ℝ≥0} {H r b c l : ℝ} {i j k : ℤ} {ω : Input}
    {w f g : List Move}

variable {G : Finset ℝ≥0} {ξ : Timeline} {W : ℝ}

def times (N : ℝ≥0) (l : ℝ) (G : Finset ℝ≥0) : Set ℝ :=
  insert 0 (insert (N:ℝ) (⋃ a ∈ G, {(a:ℝ)-l,(a:ℝ),(a:ℝ)+l}))

theorem countable_times (N : ℝ≥0) (l : ℝ) (G : Finset ℝ≥0) :
    (times N l G).Countable := by
  unfold times
  exact ((G.finite_toSet.countable.biUnion fun _ _ => by simp).insert _).insert _

theorem regular_times (T : Set ℝ) (hT : T.Countable) :
    ∀ᵐ ξ ∂process, ClockPath.Regular (Histories ξ) ∧
      ∀ d ∈ T, Histories ξ d = read (Coordinates.observe ξ) 0 d := by
  have h : ∀ᵐ ξ ∂process, ∀ d ∈ T, Histories ξ d = read (Coordinates.observe ξ) 0 d :=
    (ae_ball_iff hT).mpr fun d _ =>
      (ClockPath.exact_history d).and (read_observe 0 d) |>.mono fun _ hh =>
        hh.1.trans hh.2.symm
  exact ClockPath.regular_history.and h

theorem Mesh.simultaneous (h : Mesh N l G) (hl : (s:ℝ) ≤ l) (hT : times N l G ⊆ T)
    (hξ : ClockPath.Regular (Histories ξ)) (he : ∀ d ∈ T, Histories ξ d = read ω 0 d)
    (hy : Control T J s N H ω) (hA : A ≤ beta s)
    (hf : ∀ a ∈ G, Encounter.Narrow J a N A W (timeline ω)) :
    Simultaneous J N A (W+8*H*spatialWidth (Real.toNNReal (2*l))) ξ := by
  intro d hd α θ ha ht x z hx hz
  obtain ⟨a,hG,h₁,h₂⟩ := h.cover d hd
  obtain ⟨h₃,h₄⟩ := h.margin a hG
  have hh {d : ℝ} (hh : d ∈ ({(a:ℝ)-l,(a:ℝ),(a:ℝ)+l} : Set ℝ)) : d ∈ T :=
    hT (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_biUnion hG hh)))
  have hb := hh (show (a:ℝ)-l ∈ _ by simp)
  have hc := hh (show (a:ℝ)+l ∈ _ by simp)
  have ha' := hh (show (a:ℝ) ∈ _ by simp)
  have hl₀ := s.coe_nonneg.trans hl
  have hbc : duration ((a:ℝ)-l) (a+l) = Real.toNNReal (2*l) := by
    apply NNReal.eq
    rw [span (by linarith),Real.coe_toNNReal _ (by positivity)]
    ring
  have move {α : Slice} {x : ℤ} (hat : AtCut ξ d α) (hx : Contender J (Histories ξ N) α A x) :
      ∃ k, Encounter.Eligible J a N A k (timeline ω) ∧
        |(x:ℝ)-k| ≤ 4*H*spatialWidth (Real.toNNReal (2*l)) := by
    have hd := hat.between hξ h₁ h₂
    rw [he _ hb,he _ hc] at hd
    rw [he _ hy.finish] at hx
    rw [← hbc]
    exact hy.locate hb hc ha' (by linarith) (by linarith) h₄
      (by linarith) (by linarith) hA hd hx
  obtain ⟨i,hi,hx⟩ := move ha hx
  obtain ⟨j,hj,hz⟩ := move ht hz
  have hh := hf a hG i j hi hj
  rw [abs_le] at hx hz hh ⊢
  constructor <;> linarith only [hx,hz,hh]

theorem mesh_failure (h : Mesh N l G) (hl : (s:ℝ) ≤ l) (hA : A ≤ beta s)
    (hf : ∀ a ∈ G, process.real {ξ | ¬ Encounter.Narrow J a N A W ξ} ≤ p)
    (hg : Except Coordinates.law q (Control (Band.cuts (times N l G)) J s N H)) :
    Except process (G.card*p+q) (Simultaneous J N A
      (W+8*H*spatialWidth (Real.toNNReal (2*l)))) := by
  let T := times N l G
  let E (a : ℝ≥0) := {ω | ¬ Encounter.Narrow J a N A W (timeline ω)}
  have h₁ : Coordinates.law.real (⋃ a ∈ G, E a) ≤ G.card*p := by
    apply (measureReal_biUnion_finset_le _ _).trans
    apply (Finset.sum_le_sum fun a ha => show Coordinates.law.real (E a) ≤ p from
      (timeline_law.measureReal_preimage (Encounter.narrow_measurable J a N A W).compl.nullMeasurableSet).trans_le
        (hf a ha)).trans
    rw [Finset.sum_const,nsmul_eq_mul]
  have h₂ : Except Coordinates.law (G.card*p+q)
      (fun ω => (∀ a ∈ G, Encounter.Narrow J a N A W (timeline ω)) ∧
        Control (Band.cuts T) J s N H ω) := by
    refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add h₁ hg))
    refine measureReal_mono ?_
    intro ω hn
    exact or_iff_not_imp_left.mpr fun he hh => hn ⟨fun a ha =>
      of_not_not fun hx => he (Set.mem_biUnion ha hx),hh⟩
  apply (h₂.pull observe_law).eventually
  filter_upwards [regular_times _ (Band.cuts_countable (countable_times N l G))]
    with ξ hξ hv
  exact h.simultaneous hl (Band.subset_cuts _) hξ.1 hξ.2 hv.2 hA hv.1

end
end KPZ.Offers
