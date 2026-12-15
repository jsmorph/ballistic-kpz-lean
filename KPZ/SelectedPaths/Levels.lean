module

public import KPZ.SelectedPaths.Rules
public import KPZ.SelectedPaths.Symmetric
public import KPZ.Sharp.Straight

@[expose] public section

namespace KPZ.SelectedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω : Inputs} {u M a ε δ H p K : ℝ}
  {U : Ultrafilter ℕ} {C : ℕ → Setup}

open Sharp
variable {g : Grid} {ι : Type*} [Fintype ι] {A ζ : ℝ}

def Targets (g : Grid) (c : Setup) (A ζ : ℝ) (d : ℕ) (Y : ι → Inputs → ℝ) :=
  ∃ j < d, Sharp.mean g c (scale A j) (scale A j) ≤ ζ ∧
    scale A j * ∑ i, (inputs c.Λ).real {ω | scale A j < Y i ω} ≤ ζ

theorem levels (g : Grid) (hζ : 0 < ζ) (hA : 0 < A) (K : ℝ) :
    ∃ ε > (0:ℝ), ∃ d : ℕ, ∀ c : Setup, FrameAt g c → Frequent g c ε →
      ∀ Y : ι → Inputs → ℝ, (∀ i, Small c.Λ (Y i) K) → Targets g c A ζ d Y := by
  by_contra! hn
  have h (n : ℕ) : ∃ c : Setup, FrameAt g c ∧ Frequent g c (1/(n+1)) ∧
      ∃ Y : ι → Inputs → ℝ, (∀ i, Small c.Λ (Y i) K) ∧ ¬Targets g c A ζ n Y :=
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
  obtain ⟨d,hd⟩ := exists_nat_gt ((B*(2*2000000000)+Fintype.card ι*(2*K))/(ζ/2))
  have ht : ∀ᶠ n in (U:Filter ℕ), ∀ j < d, Sharp.mean g (C n) (scale A j) (B*scale A j) ≤ ζ/2 := by
    have hu := (eventually_all_finset (Finset.range d)).mpr (fun j _ =>
      hmean _ (hA.trans_le (scale_ge hA j)) _ le_rfl)
    simpa only [Finset.mem_range] using hu
  obtain ⟨n,h₁,h₂⟩ := (ht.and ((eventually_ge_atTop d).filter_mono hU)).exists
  obtain ⟨j,hj,hj'⟩ := symmetric_choice (hf n) hζ hA (zero_le_one.trans hB) (hy n)
    ((div_lt_iff₀ (half_pos hζ)).mp hd) h₁
  exact hnot n ⟨j,hj.trans_le h₂,hj'⟩

theorem Estimates.clip (h : Estimates g C)
    (hint : ∀ᶠ n in atTop, |pace (C n)*g.speed| < ((C n).Λ:ℝ)^10)
    (hcost : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, penalty (C n) g.speed ≤ ε)
    (hζ : 0 < ζ) (M₀ K A : ℝ) :
    ∃ k d : ℕ, M₀ < (2:ℝ)^k ∧
      ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ c : Setup, FrameAt g c →
        c.f = (C n).f.mul m → c.Λ = (C n).Λ → (C n).β ≤ A*c.β →
        ∀ Y : ι → Inputs → ℝ, (∀ i, Small c.Λ (Y i) K) →
          ∃ j < d, let B := (2:ℝ)^(k+j)
                   Sharp.mean g c B B ≤ ζ ∧ B * ∑ i, (inputs c.Λ).real {ω | B < Y i ω} ≤ ζ := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt M₀ (by norm_num : (1:ℝ) < 2)
  obtain ⟨ε,he,d,hd⟩ := levels (ι := ι) g hζ (by positivity : (0:ℝ) < 2^k) K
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
  simpa only [Targets,Sharp.scale,pow_add] using ht

end
end KPZ.SelectedPaths
