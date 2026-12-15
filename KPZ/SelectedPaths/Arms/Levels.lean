module

public import KPZ.SelectedPaths.Arms.Symmetric
public import KPZ.SelectedPaths.Assumptions

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Hull Lower Sharp

noncomputable section

open Panels

open Tests

variable {g : Grid} {C : ℕ → Setup} {A ζ : ℝ}

def Targets (g : Grid) (c : Setup) (A ζ : ℝ) (d : ℕ) (Y : ℝ → ℝ) :=
  ∃ j < d, mixedMean g c (scale A j) (scale A j) ≤ ζ ∧
    scale A j * Y (scale A j) ≤ ζ

theorem levels (g : Grid) (hζ : 0 < ζ) (hA : 0 < A) (K : ℝ) :
    ∃ ε > (0:ℝ), ∃ d : ℕ, ∀ c : Setup, FrameAt g c → Frequent g c ε →
      ∀ Y : ℝ → ℝ, Budget A K d Y → Targets g c A ζ d Y := by
  by_contra! hn
  have h (n : ℕ) : ∃ c : Setup, FrameAt g c ∧ Frequent g c (1/(n+1)) ∧
      ∃ Y : ℝ → ℝ, Budget A K n Y ∧ ¬Targets g c A ζ n Y :=
    hn _ (by positivity) n
  choose C hf hc Y hy hnot using h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U:Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hflat (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in (U:Filter ℕ), Frequent g (C n) ε := by
    refine Eventually.filter_mono hU ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (1/ε))] with n hn
    apply (hc n).mono
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ he).mp hn,he]
  obtain ⟨B,hB,hmean⟩ := clip_frequent hf hflat (half_pos hζ)
  obtain ⟨d,hd⟩ := exists_nat_gt ((B*(2*208000000)+2*K)/(ζ/2))
  have ht : ∀ᶠ n in (U:Filter ℕ), ∀ j < d, mixedMean g (C n) (scale A j) (B*scale A j) ≤ ζ/2 := by
    have hu := (eventually_all_finset (Finset.range d)).mpr (fun j _ =>
      hmean _ (hA.trans_le (scale_ge hA j)) _ le_rfl)
    simpa only [Finset.mem_range] using hu
  obtain ⟨n,h₁,h₂⟩ := (ht.and ((eventually_ge_atTop d).filter_mono hU)).exists
  have hb : Budget A K d (Y n) :=
    ⟨(hy n).1, le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h₂)
      (fun j _ _ => mul_nonneg (hA.le.trans (scale_ge hA j)) ((hy n).1 _))) (hy n).2⟩
  obtain ⟨j,hj,hj'⟩ := symmetric_choice (hf n) hζ hA (zero_le_one.trans hB) hb
    ((div_lt_iff₀ (half_pos hζ)).mp hd) h₁
  exact hnot n ⟨j,hj.trans_le h₂,hj'⟩

theorem dyadic (h : Estimates g C)
    (hint : ∀ᶠ n in atTop, |pace (C n)*g.speed| < ((C n).Λ:ℝ)^10)
    (hcost : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, penalty (C n) g.speed ≤ ε)
    (hζ : 0 < ζ) (M₀ K A : ℝ) :
    ∃ k d : ℕ, M₀ < (2:ℝ)^k ∧
      ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ c : Setup, FrameAt g c →
        c.f = (C n).f.mul m → c.Λ = (C n).Λ → (C n).β ≤ A*c.β →
        ∀ Y : ℝ → ℝ, Budget (2^k) K d Y →
          ∃ j < d, let B := (2:ℝ)^(k+j)
                   clipMean g c B ≤ ζ ∧ B * Y B ≤ ζ := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt M₀ (by norm_num : (1:ℝ) < 2)
  obtain ⟨ε,he,d,hd⟩ := levels g hζ (by positivity : (0:ℝ) < 2^k) K
  let B := max 14 (2*A)
  have hb : 0 < B := lt_of_lt_of_le (by norm_num : (0:ℝ) < 14) (le_max_left _ _)
  let δ := min 1 (ε/B)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨k,d,hk,?_⟩
  filter_upwards [h.excess δ hδ,eventual_small 1 hδ,eventually_ge_atTop 2] with m hm hm' h₂
  have hm₁ : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  filter_upwards [hm,hint,hcost _ (div_pos hδ hm₁)] with n hn hn' hp c hf hfr hΛ hq Y hy
  have hf' := frequent_of_excess hΛ hfr hq hf h₂ hδ (min_le_left _ _) hm' hn'
    ((le_div_iff₀ hm₁).mp hp) hn
  have ht := hd c hf (hf'.mono ((le_div_iff₀' hb).mp (min_le_right _ _))) Y hy
  have hp₀ : Passable g c := by
    have hs : slope g c = slope g (C n) := by
      simp only [slope,hfr,Frame.mul,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
      have := (C n).layers
      field_simp
    rw [Passable,hs]
    exact passable hn'
  obtain ⟨j,hj,h₁,h₂⟩ := ht
  refine ⟨j,hj,?_⟩
  dsimp only
  rw [symmetric_mean hf hp₀ (by positivity)]
  simpa only [Sharp.scale,pow_add] using And.intro h₁ h₂

end
end KPZ.SelectedPaths.Arms
