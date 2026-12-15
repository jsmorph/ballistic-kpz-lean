module

public import KPZ.SelectedPaths.Arms.Retain

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Hull Lower Sharp

noncomputable section

open Panels

variable {g : Grid} {c : Setup} {ω : Inputs} {X : ℤ → ℤ}
  {J P h L m H N : ℕ} {C : ℕ → Setup}
  {a : Phases g} {A B ζ α δ η ε : ℝ} {F : ℕ → ℝ}

theorem exclude (hs : Spacing J P) (hg : FrameAt g c) (hh : 4*J+100 ≤ h)
    (s : Settings ζ α A B δ h ((m:ℝ)+1) H)
    (hH : H = (m+1)*h) (hL : 0 < L) (hN : N = L*H+h)
    (hx : steps X) (hm : Monotone F) (hf : Bound g c X N F)
    (hz : ∑ i ∈ Finset.range L, rise g F H i ≤ δ*L)
    (hpay : payment c X N ω ≤ ζ/64*N)
    (he : EndCost g c J P h N ζ) (hu : Safe g c P N ω X α (ζ/64))
    (hv : ζ/2*(L*H:ℝ) ≤
      ∑ i ∈ Finset.range L, planned g c J h H A B a (rowPoint g c X H i) ω) : False := by
  obtain ⟨M,I,hc⟩ := schedule_exists hs hg hx ω hh
  have hn : N = L*(m+1)*h+h := by rw [hN,hH,Nat.mul_assoc]
  have hl : (L:ℝ)*H ≤ N := by exact_mod_cast (show L*H ≤ N by omega)
  obtain ⟨S,hS,q,hq,hq',hb⟩ := retain (a := a) hc hg hf hm hx hH (by omega : L*H ≤ N) s.pos.le s.cap
  have hr := s.retained (Nat.cast_nonneg L) hz
    ((sub_le_sub (sub_le_sub hv le_rfl) le_rfl).trans hq)
  have hl' : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hw := s.omitted_small hl'.le hz hl ((show 0 ≤ ζ/4*(L*H:ℝ) from
    mul_nonneg (by have := s.level; positivity) (by positivity)).trans hr) hq'
  have hu' := hu (start g)
  obtain ⟨hω,hX⟩ := identity_shift g c ω X
  rw [hω,hX] at hu'
  have ht := hu' S M (fun t => M (t+1)) (hc.family hn hS) ((hc.time_used S).trans hw)
  have hd := he X ω _ M I hc hn hx
  have hn' : (N:ℝ) ≤ 2*(L*H:ℝ) := by
    have h₁ : h ≤ H := hH.symm ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
    have h₂ := h₁.trans (Nat.le_mul_of_pos_left H hL)
    exact_mod_cast (show N ≤ 2*(L*H) by omega)
  exact s.conflict hl' hn' hr (hb.trans
    (add_le_add (hd.trans (add_le_add hpay le_rfl)) ht))

def calm (g : Grid) (c : Setup) (J h H : ℕ) (A B ζ : ℝ) (L : ℕ) (ω : Inputs) :=
  ∀ x, ItineraryBound L x →
    ∑ i ∈ Finset.range L, Panels.bit (flag g c J h H A B ζ (x i) ω) ≤ ζ/2/(ζ+3*(A+B))*L

theorem clip_contra (hs : Spacing J P) (hg : FrameAt g c) (hh : 4*J+100 ≤ h)
    (s : Settings ζ α A B δ h ((m:ℝ)+1) H)
    (hH : H = (m+1)*h) (hp : 0 < η) (hη : η ≤ ζ/64) (hε : η ≤ ε)
    (hr : η*(2*H) ≤ δ*g.σ)
    (hx : Frequent g c η)
    (hu : OnEvents (inputs c.Λ)
      (fun N ω => ∀ X, Straight g c N ω X ε → Safe g c P N ω X α (ζ/64)))
    (hc : OnEvents (inputs c.Λ) (calm g c J h H A B ζ)) : False := by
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
  obtain ⟨a,ha⟩ := high_pair s.pos.le s.positive.le h₂ s.level (hC _ ht)
  exact exclude (a := a) hs hg hh s hH hL (N := total L) rfl hY hm hB
    ((rise_total hm hf₀ (Nat.le_add_right (L*H) h) g).trans hv)
    (hpay.trans (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _))) he
    (hU _ (Straight.mono ⟨hY,h₀,hpay,F,hm,hf₀,hf₁,hF⟩ hε)) ha

theorem clip_frequent {U : Ultrafilter ℕ} (hf : ∀ n, FrameAt g (C n))
    (hflat : ∀ ε > (0:ℝ), ∀ᶠ n in (U:Filter ℕ), Frequent g (C n) ε) (hz : 0 < ζ) :
    ∃ R ≥ (1:ℝ), ∀ A > (0:ℝ), ∀ B ≥ R*A,
      ∀ᶠ n in (U : Filter ℕ), mixedMean g (C n) A B ≤ ζ := by
  have hs : Spacing 400000 4800000 := ⟨le_rfl,by decide⟩
  let z := ζ/4
  have hz' : 0 < z := by unfold z; positivity
  obtain ⟨t,ht⟩ := room 400000 hz'
  have ht' : 0 < t := by have := ht.1; omega
  obtain ⟨ε,α,hε,hα,hu⟩ := safe_paths hs hf (by positivity : 0 < z/64) U
  obtain ⟨R,hr,hs'⟩ := settings hz' hα ht'
  refine ⟨R,hr,?_⟩
  intro A hA B hB
  have hB' : 0 < B := lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le hr) hA) hB
  obtain ⟨δ,hδ,hd⟩ := hs' A hA B hB
  have htend : Tendsto (fun m : ℕ => (m+1)*t) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => (Nat.le_succ m).trans
      (Nat.le_mul_of_pos_right _ ht')) tendsto_id
  obtain ⟨m,hM,hc⟩ := (hd.and (htend.eventually (flags_few g hA.le hB'.le hz'
    (by positivity : 0 < z/2/(z+3*(A+B))) ht))).exists
  let H := (m+1)*t
  have hh : 0 < (H:ℝ) := hM.length
  let η := min ε (min (z/64) (δ*g.σ/(2*H)))
  have hη : 0 < η := by have := g.σ_pos; unfold η; positivity
  have he : η ≤ min (z/64) (δ*g.σ/(2*H)) := min_le_right _ _
  filter_upwards [hu,hflat _ hη] with n hn hn'
  by_contra! hh'
  exact clip_contra hs (hf n) ht.1 hM rfl hη (he.trans (min_le_left _ _))
    (min_le_left _ _) ((le_div_iff₀ (by positivity : 0 < 2*(H:ℝ))).mp
      (he.trans (min_le_right _ _))) hn' hn (hc m rfl _ (hf n) (by unfold z; linarith only [hh']))

end
end KPZ.SelectedPaths.Arms
