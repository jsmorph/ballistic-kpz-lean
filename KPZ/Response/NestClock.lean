module

public import KPZ.Response.NestProjection

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse
open scoped ENNReal Classical

open Shell Geometry

def offsets (c : Center) (T : Set ℝ) :=
  Set.range ((↑) : ℚ → ℝ) ∪ ((fun a : ℝ => a-c.2) '' T)

def relative (c : Center) (T : Set ℝ) := Band.cuts (offsets c T)

structure Clock (c : Center) (N : ℝ≥0) (T : Set ℝ) (x : Input) : Prop where
  absolute : Annulus.Sampled T x
  centered : Annulus.Sampled (relative c T) (recenter c x)
  full : Annulus.Sampled (horizons (relative c T) c N) (recenter c x)
  sync : Relates c x (recenter c x) (relative c T)

structure Clear (μ : Modulus) (K τ : ℝ) (c : Center) (N r : ℝ≥0) (T : Set ℝ)
    (x : Input) : Prop extends Clock c N T x where
  bound : AtRadius μ (relative c T) (recenter c x) N (8*r) K τ

structure Usable (μ : Modulus) (K τ : ℝ) (c : Center) (N r : ℝ≥0) (T : Set ℝ)
    (W : Set Tile) (x : Input) : Prop where
  old : Clear μ K τ c N r T x
  error : law.real {z | ¬Clear μ K τ c N r T (fill W x z)} ≤ 1/8

variable {c : Center} {T : Set ℝ} {N : ℝ≥0} {a b : ℝ}

theorem offset_mem (c : Center) (ha : a ∈ T) : a-c.2 ∈ relative c T :=
  Band.subset_cuts _ (.inr (Set.mem_image_of_mem _ ha))

theorem offset_zero (c : Center) (T : Set ℝ) : 0 ∈ relative c T :=
  Band.subset_cuts _ (.inl ⟨0,by simp⟩)

theorem offset_countable (c : Center) (ht : T.Countable) : (relative c T).Countable :=
  Band.cuts_countable ((Set.countable_range _).union (ht.image _))

theorem clock_ae (c : Center) (N : ℝ≥0) (ht : T.Countable) :
    ∀ᵐ x ∂law, Clock c N (Band.cuts T) x := by
  have hs := Band.cuts_countable ht
  have hr := offset_countable c hs
  have ho : (offsets c (Band.cuts T)).Countable := (Set.countable_range _).union (hs.image _)
  have hm := (recenter_law c).quasiMeasurePreserving
  filter_upwards [Annulus.sampled ht,hm.ae (Annulus.sampled ho),
    hm.ae (sampled_horizons hr c N),relates c hr] with x h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem Clock.read_eq {x : Input} (h : Clock c N T x) (ha : a ∈ T) (hb : b ∈ T) :
    read x a b = field c.1 (recenter c x) (a-c.2,b-c.2) := by
  simpa only [sub_add_cancel] using h.sync _ (offset_mem c ha) _ (offset_mem c hb)

theorem real_mono_ae {s t : Set Input} (h : s ≤ᵐ[law] t) :
    law.real s ≤ law.real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

theorem Rows.usable {M D : ℕ} {l : Fin M → ℕ} {d : ComparisonData}
    {k K τ : ℝ} {μ : Modulus} {W : Fin M → Set Tile} {U : ℕ → Fin M → Set Pair}
    (h : Rows (fun i => l i + 3) d (relative c (Band.cuts T)) k c W U)
    (ht : T.Countable)
    (hb : ∀ i, ∀ y, Tested d (relative c (Band.cuts T)) y D (l i+3) →
      AtRadius μ (relative c (Band.cuts T)) y N (8*dyad (l i)) K τ) :
    ∀ᵐ x ∂law, ∀ i, x ∈ regular (rejected U D) i →
      Usable μ K τ c N (dyad (l i)) (Band.cuts T) (W i) x := by
  have hs := clock_ae c N ht
  have hf (i : Fin M) := Measure.ae_ae_of_ae_prod ((fill_law (W i)).quasiMeasurePreserving.ae hs)
  have ht' (q : ℚ) : (q:ℝ) ∈ relative c (Band.cuts T) := Band.subset_cuts _ (.inl ⟨q,rfl⟩)
  filter_upwards [hs,ae_all_iff.mpr hf] with x hx hy i hi
  have h₀ : law.real (Prod.mk x ⁻¹' rejected U D i) ≤ 1/8 := hi
  obtain ⟨z,hz⟩ : ∃ z, (x,z) ∉ rejected U D i := by
    by_contra! hz
    rw [show Prod.mk x ⁻¹' rejected U D i = Set.univ from Set.eq_univ_of_forall hz,
      probReal_univ] at h₀
    norm_num at h₀
  refine ⟨⟨hx,hb i _ ⟨hx.centered,ht',(h.control hz).1⟩⟩,(real_mono_ae ?_).trans h₀⟩
  filter_upwards [hy i] with w hw hW
  exact by_contra fun hv => hW ⟨hw,hb i _ ⟨hw.centered,ht',(h.control hv).2⟩⟩

end Nest

end Coordinates

end Response

end
end KPZ
