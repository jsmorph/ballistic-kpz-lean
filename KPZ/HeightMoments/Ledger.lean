module

public import KPZ.HeightMoments.Vertical
public import KPZ.HeightMoments.Variance

@[expose] public section

namespace KPZ.HeightMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Fields

variable {t : ℝ≥0} {ξ : Timeline} {D : Box} {p : List ℕ} {a b : ℝ}

theorem initial_law (t : ℝ≥0) :
    MeasurePreserving (fun ξ : Timeline => ξ (0,t)) process (clocks t) := by
  simpa [duration] using clock_law 0 (t:ℝ)

structure Ordered (t : ℝ≥0) (ξ : Timeline) : Prop where
  zero : ξ (0,0) = empty
  finite : FiniteDepth (ξ (0,t)) 0
  consistent : ∀ a ∈ cuts t, Consistent (ξ (0,a))
  concat : ∀ a ∈ cuts t, ∀ b ∈ cuts t, a ≤ b → ξ (0,b) = join (ξ (0,a),ξ (a,b))

theorem ordered (t : ℝ≥0) : ∀ᵐ ξ ∂process, Ordered t ξ := by
  have hc : ∀ᵐ ξ ∂process, ∀ a ∈ cuts t, Consistent (ξ (0,a)) :=
    (ae_ball_iff (cuts_countable t)).mpr fun a _ =>
      (clock_law _ _).quasiMeasurePreserving.ae (clocks_consistent _)
  have he : ∀ᵐ ξ ∂process, ∀ a ∈ cuts t, ∀ b ∈ cuts t, a ≤ b →
      ξ (0,b) = join (ξ (0,a),ξ (a,b)) := by
    refine (ae_ball_iff (cuts_countable t)).mpr fun a ha =>
      (ae_ball_iff (cuts_countable t)).mpr fun b _ => ae_all_iff.mpr fun hab => ?_
    exact concat (cuts_sub _ ha).1 hab
  filter_upwards [hc,he,inactive (le_refl 0),(initial_law t).quasiMeasurePreserving.ae
    (finite_depth t)] with ξ hc he hz hd using ⟨hz,hd 0,hc,he⟩

theorem Ordered.append (h : Ordered t ξ) (ha : a ∈ cuts t) (hb : b ∈ cuts t) (hab : a ≤ b)
    (D : Box) : ξ (0,b) D = ξ (0,a) D ++ ξ (a,b) D := by
  rw [h.concat a ha b hb hab,join]

theorem Ordered.length (h : Ordered t ξ) (ha : a ∈ cuts t) (hb : b ∈ cuts t) (hab : a ≤ b)
    (D : Box) : (ξ (0,a) D).length ≤ (ξ (0,b) D).length := by
  rw [h.append ha hb hab,List.length_append]
  omega

theorem Ordered.monotone (h : Ordered t ξ) (D : Box) (p : List ℕ) :
    MonotoneOn (ledger ξ D p) (cuts t) :=
  fun _ ha _ hb hab => earned_mono p (h.length ha hb hab D)

theorem Ordered.realize (h : Ordered t ξ) (hp : Returns t ξ D p)
    (ha : a ∈ cuts t) (hb : b ∈ cuts t) (hab : a ≤ b) :
    ∃ y w, Path (ξ (a,b) D) y w ∧
      (score w:ℝ) = ledger ξ D p b - ledger ξ D p a := by
  have hh := hp.2
  rw [h.append hb (cut_end _) (cuts_sub _ hb).2,h.append ha hb hab] at hh
  rw [ledger,ledger,h.append ha hb hab,List.length_append]
  exact hh.portion

theorem Ordered.lower (h : Ordered t ξ) :
    speed*t - vertical (ξ (0,t)) ≤ Z t ξ := by
  refine le_csInf (feasible_exists t ξ) ?_
  rintro _ ⟨D,p,hp,hq⟩
  obtain ⟨w,hw,he,hs⟩ := hp.2.path
  have hl := PressureBlocks.score0_of_leg (D := D) (k := p.sum) (y := 0) h.finite
    ⟨w,hw,he,hs.ge⟩
  have h₁ := hq 0 (cut_zero _) _ (cut_end _) t.coe_nonneg
  rw [ledger,earned_end hp.2,ledger,h.zero] at h₁
  simp only [empty,List.length_nil,earned,List.take_zero,List.sum_nil,Nat.cast_zero,
    sub_zero] at h₁
  exact (sub_le_sub_left hl _).trans h₁

theorem Ordered.upper (h : Ordered t ξ) : Z t ξ ≤ speed*t := by
  obtain ⟨p,hp,_⟩ := itinerary_of_leg (Leg.wait (ξ (0,t) {0}) 0)
  exact Z_le ⟨{0},p,⟨Finset.mem_singleton_self _,hp⟩,portions_bounded (h.monotone _ _)⟩

end
end KPZ.HeightMoments
