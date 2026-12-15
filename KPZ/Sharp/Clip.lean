module

public import KPZ.Sharp.Exclude

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Junction Hull Panels Lower

variable {g : Grid} {c : Setup} {ω : Inputs} {X : ℤ → ℤ}
  {J P h L m H N D : ℕ} {A B ζ α δ η ε : ℝ} {C : ℕ → Setup}

theorem coexist {Q : ℕ → Inputs → Prop} {f : ℕ → ℕ}
    (hx : Frequent g c η) (h : OnEvents (inputs c.Λ) Q) (hf : Tendsto f atTop atTop) :
    ∀ᶠ L : ℕ in atTop, ∃ ω X, Q L ω ∧ Straight g c (f L) ω X η := by
  filter_upwards [hf.eventually (hx (1/4) (by norm_num)),h.measure
    (show (0:ℝ) < 1/4 by norm_num)] with L hL hL'
  by_contra hne
  have he : Set.univ ⊆ {ω | ¬ ∃ X, Straight g c (f L) ω X η} ∪ {ω | ¬ Q L ω} := by
    intro ω _
    by_cases hh : Q L ω
    · exact .inl fun ⟨X,hX⟩ => hne ⟨ω,X,hh,hX⟩
    exact .inr hh
  have ht := (measureReal_mono he (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hL hL'))
  norm_num at ht

def calm (g : Grid) (c : Setup) (H : ℕ) (A B ζ : ℝ) (L : ℕ) (ω : Inputs) :=
  ∀ x, ItineraryBound L x →
    ∑ i ∈ Finset.range L, Panels.bit (alarm g c H A B ζ (x i) ω) ≤ ζ/2/(ζ+3*(A+B))*L

theorem clip_contra (hs : Spacing J P) (hg : FrameAt g c) (hh : 4*J+100 ≤ h)
    (s : Settings ζ α A B δ h ((m:ℝ)+1) H)
    (hH : H = (m+1)*h) (hp : 0 < η) (hη : η ≤ ζ/64) (hε : η ≤ ε)
    (hr : η*(2*H) ≤ δ*g.σ)
    (hx : Frequent g c η)
    (hu : OnEvents (inputs c.Λ)
      (fun N ω => ∀ X, Straight g c N ω X ε → Safe g c P N ω X α (ζ/64)))
    (hc : OnEvents (inputs c.Λ) (calm g c H A B ζ)) : False := by
  have h₁ : h ≤ H := by rw [hH]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  have h₂ : 40 ≤ H := by omega
  have h₃ : 0 < H := by omega
  let total (L : ℕ) := L*H+h
  have hf : Tendsto total atTop atTop :=
    tendsto_atTop_mono (f := id) (fun L => (Nat.le_mul_of_pos_right L h₃).trans
      (Nat.le_add_right _ _)) tendsto_id
  obtain ⟨L,⟨ω,X,⟨hC,hU⟩,hX⟩,he,hL⟩ := ((coexist hx (hc.and (hu.reindex hf)) hf).and
    ((hf.eventually (endCost_eventually g c J P h s.level)).and (eventually_gt_atTop 0))).exists
  obtain ⟨hY,h₀,hpay,F,hm,hf₀,hf₁,hF⟩ := hX
  have hu' : total L ≤ 2*(L*H) := by
    have := h₁.trans (Nat.le_mul_of_pos_left H hL)
    unfold total
    omega
  have hv : F (total L)/g.σ ≤ δ*L := by
    rw [div_le_iff₀ g.σ_pos]
    have ht : (total L:ℝ) ≤ 2*(L*H:ℝ) := by exact_mod_cast hu'
    linarith only [hf₁,mul_le_mul_of_nonneg_left ht hp.le,
      mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg L)]
  have hB : Bound g c X (total L) F := hF
  have ht := hB.row_tour hm hf₀ h₀ (Nat.le_add_right (L*H) h)
    (hv.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) s.small))
  obtain ⟨a,ha⟩ := high_phase s.pos.le s.positive.le h₂ s.level (hC _ ht)
  exact exclude hs hg hh s hH hL (N := total L) rfl hY hm hB
    ((rise_total hm hf₀ (Nat.le_add_right (L*H) h) g).trans hv)
    (hpay.trans (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _))) he
    (hU _ (Straight.mono ⟨hY,h₀,hpay,F,hm,hf₀,hf₁,hF⟩ hε)) ha

theorem clip_frequent {U : Ultrafilter ℕ} (hf : ∀ n, FrameAt g (C n))
    (hflat : ∀ ε > (0:ℝ), ∀ᶠ n in (U:Filter ℕ), Frequent g (C n) ε) (hz : 0 < ζ) :
    ∃ R ≥ (1:ℝ), ∀ A > (0:ℝ), ∀ B ≥ R*A,
      ∀ᶠ n in (U : Filter ℕ), mean g (C n) A B ≤ ζ := by
  have hs : Spacing 400000 4800000 := ⟨le_rfl,by decide⟩
  let t : ℕ := 2000000
  have ht : 4*400000+100 ≤ t := by decide
  have ht' : 0 < t := by decide
  let z := ζ/2
  have hz' : 0 < z := half_pos hz
  obtain ⟨ε,α,hε,hα,hu⟩ := safe_paths hs hf (by positivity : 0 < z/64) U
  obtain ⟨R,hr,hs'⟩ := settings hz' hα ht'
  refine ⟨R,hr,?_⟩
  intro A hA B hB
  have hB' : 0 < B := lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le hr) hA) hB
  obtain ⟨δ,hδ,hd⟩ := hs' A hA B hB
  have htend : Tendsto (fun m : ℕ => (m+1)*t) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => (Nat.le_succ m).trans
      (Nat.le_mul_of_pos_right _ ht')) tendsto_id
  obtain ⟨m,hM,hc⟩ := (hd.and (htend.eventually (alarms_few g hA.le hB'.le hz'
    (by positivity : 0 < z/2/(z+3*(A+B)))))).exists
  let H := (m+1)*t
  have hh : 0 < (H:ℝ) := hM.length
  let η := min ε (min (z/64) (δ*g.σ/(2*H)))
  have hη : 0 < η := by have := g.σ_pos; unfold η; positivity
  have he : η ≤ min (z/64) (δ*g.σ/(2*H)) := min_le_right _ _
  filter_upwards [hu,hflat _ hη] with n hn hn'
  by_contra! hh'
  exact clip_contra hs (hf n) ht hM rfl hη (he.trans (min_le_left _ _))
    (min_le_left _ _) ((le_div_iff₀ (by positivity : 0 < 2*(H:ℝ))).mp
      (he.trans (min_le_right _ _))) hn' hn (hc _ (hf n) (by unfold z; linarith only [hh']))

theorem Rigid.clip (h : Rigid g D C) (hz : 0 < ζ) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ R ≥ (1:ℝ), ∀ A > (0:ℝ), ∀ B ≥ R*A,
      ∀ᶠ n in (U : Filter ℕ), mean g (C n) A B ≤ ζ :=
  clip_frequent h.frame (fun _ he => (h.flat _ he).filter_mono hU) hz

end
end KPZ.Sharp
