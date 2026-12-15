module

public import KPZ.Exchange.Tails

@[expose] public section

namespace KPZ.Exchange

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ : LineLaw} {P Q R : FieldLaw} {n m : ℕ} {s t r : Time}
  {p q y x z u δ D : ℝ} {f g : Line} {F G : Passage} {w : Pair}

open Flat (Double)
open TiltLaw (advance more)
variable {h : ℝ} {v : Double}

def Sound (s r t : Time) (p y : Fin n → ℝ) (q u h : ℝ) (w : Double × Passage) :=
  ∀ i, Safe s r t (p i) q (y i) u h w.1 w.2

def Aligned (s t : Time) (p y : Fin n → ℝ) (q u h : ℝ) (v : Double) :=
  ∀ i, JointLaw.LocalAgreement s t (p i) q (y i) u h v

theorem safe_tail (hp : Normalized σ P) (hq : Normalized σ Q)
    (hr : Normalized σ R) (T : ℝ≥0) (p q y : ℝ) (N m : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ s r t : Time, r.val = (1/u^m)^3 → t.val ≤ T →
      Except (((σ.prod Q).prod P).prod R : Measure (Double × Passage)) (4*(1/u^N))
        (fun w => Safe s r t p q y u (1/u^m) w.1 w.2) := by
  filter_upwards [cap_tail hp T p y N,near_tail hr p N m,near_tail hr q N m]
    with u hc hn hn' s r t ht ht'
  let μ := (((σ.prod Q).prod P).prod R : Measure (Double × Passage))
  have ha : MeasurePreserving Prod.fst μ ((σ.prod Q).prod P) := measurePreserving_fst
  have hb : MeasurePreserving (fun w : Double × Passage => ((w.1.1,w.2),w.1.2))
      μ (((σ.prod Q).prod R).prod P) := Flat.flip_last _ _ _
  have hc' : MeasurePreserving (fun w : Double × Passage => (w.1.1,w.2))
      μ ((σ.prod Q).prod R) := by
    simpa only [Function.comp_def] using measurePreserving_fst.comp hb
  have hd : MeasurePreserving (fun w : Double × Passage => (advance s p w.1.1,w.1.2))
      μ (σ.prod P) := by
    simpa only [ProbabilityMeasure.toMeasure_prod,Function.comp_def,Prod.map,id_eq] using
      ((hq.stationary s p).prod (MeasurePreserving.id (P : Measure Passage))).comp ha
  have he : MeasurePreserving (fun w : Double × Passage => (advanced s r p (w.1.1,w.2),w.1.2))
      μ (σ.prod P) := by
    simpa only [ProbabilityMeasure.toMeasure_prod,Function.comp_def,Prod.map,id_eq] using
      ((advanced_law hq hr s r p).prod (MeasurePreserving.id (P : Measure Passage))).comp hb
  have hf (a : ℝ) : MeasurePreserving (fun w : Double × Passage => (advance s a w.1.1,w.2))
      μ (σ.prod R) := by
    simpa only [ProbabilityMeasure.toMeasure_prod,Function.comp_def,Prod.map,id_eq] using
      ((hq.stationary s a).prod (MeasurePreserving.id (R : Measure Passage))).comp hc'
  have h₁ := (hc t ht').pull hd
  have h₂ := (hc t ht').pull he
  have h₃ := (hn r ht).pull (hf p)
  have h₄ := (hn' r ht).pull (hf q)
  have hl : (1/u^N + 1/u^N) + (1/u^N + 1/u^N) ≤ 4*(1/u^N) := by linarith
  apply (((h₁.and h₂).and (h₃.and h₄)).mono hl).eventually
  filter_upwards [hc'.quasiMeasurePreserving.ae (full_local hq hr s r p)] with w hw hx
  simp only [addDrift] at hx
  exact ⟨(shifted s p w.1.1).capped hx.1.1,hw.2.capped hx.1.2,
    (shifted s p w.1.1).near hx.2.1,(shifted s q w.1.1).near hx.2.2⟩

theorem sound (hp : Normalized σ P) (hq : Normalized σ Q) (hr : Normalized σ R)
    (T : ℝ≥0) (p y : Fin n → ℝ) (q : ℝ) (m : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ s r t : Time, r.val = (1/u^m)^3 → t.val ≤ T →
      Except (((σ.prod Q).prod P).prod R : Measure (Double × Passage))
        (n*(4*(1/u^(3*m+3)))) (Sound s r t p y q u (1/u^m)) := by
  filter_upwards [eventually_all.mpr (fun i => safe_tail hp hq hr T (p i) q (y i) (3*m+3) m)]
    with u hu s r t ht ht'
  unfold Sound
  simpa only [Fintype.card_fin] using
    Spatial.simultaneous (fun i => hu i s r t ht ht')

theorem aligned (h : JointLaw.BranchBound σ Q P) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (p y : Fin n → ℝ) (q : ℝ) (hq : ∀ i, p i ≤ q) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ u : ℝ in atTop,
      ∀ s t : Time, s.val ∈ Icc a b → t.val ∈ Icc a b →
      Except ((σ.prod Q).prod P : Measure Double)
        (n*(1/u^(m+5))) (Aligned s t p y q u (1/u^m)) := by
  filter_upwards [h a b ha hab] with m hm
  filter_upwards [hm,eventually_all.mpr (fun i => eventually_ge_atTop |p i|),
    eventually_ge_atTop |q|,eventually_all.mpr (fun i => eventually_ge_atTop |y i|)]
    with u hu hp hq' hy s t hs ht
  unfold Aligned
  simpa only [Fintype.card_fin] using Spatial.simultaneous
    (fun i => hu s t hs ht (p i) q (y i) (hp i) hq' (hy i) (hq i))

end

end KPZ.Exchange
