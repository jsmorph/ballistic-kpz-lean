module

public import KPZ.Exchange.Step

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

variable {s' t' : Time}

private def addTime {b : ℝ} (hb : 0 ≤ b) (t : Time) : Time :=
  ⟨t.val+b,add_pos_of_pos_of_nonneg t.property hb⟩

private theorem shifted_step {f : Time → Time → ℂ} (hf : Flat.SmallStep f)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Flat.SmallStep (fun s t => f (addTime ha s) (addTime hb t)) := by
  intro L H hL ε hε
  obtain ⟨η,hη,h⟩ := hf L (H+a+b) hL ε hε
  refine ⟨η,hη,fun r s t hr hs ht => ?_⟩
  simp only [show addTime ha (more r s) = more r (addTime ha s) from
    Subtype.ext (add_assoc _ _ _), show addTime hb (more r t) = more r (addTime hb t) from
    Subtype.ext (add_assoc _ _ _)]
  apply h _ _ _ hr
  · change s.val+a ∈ Icc _ _
    constructor <;> linarith [hs.1,hs.2]
  change t.val+b ∈ Icc _ _
  constructor <;> linarith [ht.1,ht.2]

private theorem slide {f : Time → Time → ℂ} (hf : Flat.SmallStep f)
    (he : s.val+t.val = s'.val+t'.val) (hl : s.val < s'.val) : f s t = f s' t' := by
  let x : Time := ⟨min s.val t'.val,lt_min s.property t'.property⟩
  let y : Time := ⟨x.val+(s'.val-s.val),add_pos x.property (sub_pos.mpr hl)⟩
  have ha : 0 ≤ s.val-x.val := sub_nonneg.mpr (min_le_left _ _)
  have hb : 0 ≤ t'.val-x.val := sub_nonneg.mpr (min_le_right _ _)
  have hv : x.val < y.val := lt_add_of_pos_right _ (sub_pos.mpr hl)
  have hh := (shifted_step hf ha hb).swap hv
  change f (addTime ha x) (addTime hb y) = f (addTime ha y) (addTime hb x) at hh
  rw [show addTime ha x = s from Subtype.ext (by simp [addTime]),
      show addTime hb y = t from Subtype.ext (by simp only [addTime,y];linarith),
      show addTime ha y = s' from Subtype.ext (by simp only [addTime,y];linarith),
      show addTime hb x = t' from Subtype.ext (by simp [addTime])] at hh
  exact hh

theorem telescope {f : Time → Time → ℂ} (hf : Flat.SmallStep f)
    (he : s.val+t.val = s'.val+t'.val) : f s t = f s' t' := by
  rcases lt_trichotomy s.val s'.val with h|h|h
  · exact slide hf he h
  · exact congrArg₂ f (Subtype.ext h) (Subtype.ext (by linarith only [h,he]))
  exact (slide hf he.symm h).symm

private def read (w : Line × (Fin n → ℝ)) : ℚ ⊕ Fin n → ℝ
  | .inl q => w.1 q
  | .inr i => w.2 i

private theorem embedding : MeasurableEmbedding (read (n := n)) := by
  have hm : Measurable (read (n := n)) := by
    apply Measurable.of_eval
    rintro (q|i)
    · exact (ContinuousMap.measurable_eval _).comp measurable_fst
    exact (measurable_pi_apply i).comp measurable_snd
  refine hm.measurableEmbedding fun f g he => Prod.ext ?_ ?_
  · exact Flat.readLine_embedding.injective (funext fun q => congrFun he (.inl q))
  exact funext fun i => congrFun he (.inr i)

private theorem decompose {S : Finset (ℚ ⊕ Fin n)} (L : StrongDual ℝ (S → ℝ)) :
    ∃ (a : Fin n → ℝ) (b : Line → ℝ), Measurable b ∧
      ∀ w, Flat.phase (L (S.restrict (read w))) = probe a b w := by
  let e (i : Fin n) := S.restrict (read (0,fun j => if j = i then 1 else 0))
  let base (f : Line) := S.restrict (read (f,(0:Fin n → ℝ)))
  have hm : Measurable base := (Finset.measurable_restrict S).comp
    (embedding.measurable.comp (measurable_id.prodMk measurable_const))
  refine ⟨fun i => L (e i),L ∘ base,L.continuous.measurable.comp hm,fun w => ?_⟩
  have he : S.restrict (read w) = base w.1 + ∑ i, w.2 i • e i := by
    ext ⟨j,hj⟩
    cases j <;> simp [base,e,read,Finset.sum_apply]
  rw [he,map_add,map_sum]
  simp only [map_smul,smul_eq_mul,mul_comm,probe,test,Function.comp_apply]

theorem interior (hp : Normalized σ P) (hq : Normalized σ Q) (hs : Flat.Growth σ)
    (ha : ∀ r, Transition.Agreement σ P Q r) (h : JointLaw.BranchBound σ Q P)
    (p y : Fin n → ℝ) (he : s.val+t.val = s'.val+t'.val) :
    IdentDistrib (blend s t p y) (blend s' t' p y)
      ((σ.prod Q).prod P : Measure Double) ((σ.prod Q).prod P) := by
  have hm := measurable_blend s t p y
  have hm' := measurable_blend s' t' p y
  refine ⟨hm.aemeasurable,hm'.aemeasurable,Flat.determine embedding ?_⟩
  intro S L
  obtain ⟨a,b,hb,hf⟩ := decompose L
  simp_rw [hf]
  have h₀ := measurable_probe a hb
  rw [integral_map hm.aemeasurable h₀.aestronglyMeasurable,
    integral_map hm'.aemeasurable h₀.aestronglyMeasurable]
  exact telescope (small_step hp hq hs ha h p y a hb) he

end

end KPZ.Exchange
