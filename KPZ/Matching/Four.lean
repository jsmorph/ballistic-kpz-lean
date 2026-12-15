module

public import KPZ.Matching.Filling

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open ShortRows

variable {N : ℝ≥0} {T : Scale} {w : Window} {ℓ : ℕ} {R : Set ℝ}
    {s : Row → ℝ} {Y Z U : Pair} {y z u : Input} {a b D δ H e p C η L : ℝ}
    {m x : ℤ}

variable {i j : Bool}

variable {f g : Experiment} {q : Points} {r₀ : Bool → ℝ}

def selection (w : Window) (q : Points) (i j : Bool) : Sample :=
  (pick i (group q).1,assignment w.box i j (group q).2)

def Every (w : Window) (F : Sample → Prop) (q : Points) :=
  ∀ i j, F (selection w q i j)

theorem Every.of_pair {F : Sample → Prop} (h₁ : F q.1 ∧ F q.2)
    (h₂ : F (exchange w.box q).1 ∧ F (exchange w.box q).2) :
    Every w F q := by
  intro i j
  cases i <;> cases j
  · rw [selection,assignment_self]; exact h₁.1
  · exact h₂.1
  · exact h₂.2
  · rw [selection,assignment_self]; exact h₁.2

def Prepared (R : Set ℝ) (N : ℝ≥0) (v : Sample) :=
  Annulus.Sampled R v.2 ∧ Annulus.Sampled (horizons R v.1 N) v.2

def fieldAt (N : ℝ≥0) (f g : Experiment) (q : Points) (r₀ : Bool → ℝ) (i : Bool) :
    World N := ⟨pick i (group q).1,pick i (f,g),pick i (group q).2,r₀ i⟩

abbrev Seeds (T : Scale) (N : ℝ≥0) (f g : Experiment) (q : Points) (r₀ : Bool → ℝ) :=
  ∀ i, Seed T (fieldAt N f g q r₀ i)

def Wins {r : ℝ≥0} (d : Targets lines r D δ) (R : Set ℝ) (H e : ℝ) (w : Window)
    (s : Row → ℝ) (Y Z : Pair) :=
  ∀ i j k, Outcome (d (Row.label k i j) k) R (k.start r) (k.stop r) (s k) H e
    (assignment w.box i j Y) (assignment w.box i j Z)

def regularRows (T : Scale) (v : Sample) := RegularOn T v.2

theorem seeds (hy : Every w (Prepared T.S N) q) (hl : Every w (regularRows T) q)
    (hf : OriginalAt T f N q.1.1 q.1.2) (hg : OriginalAt T g N q.2.1 q.2.2) :
    ∃ r₀, Nonempty (Seeds T N f g q r₀) := by
  have h₁ := hy false false
  have h₂ := hy true true
  have h₃ := hl false false
  have h₄ := hl true true
  simp only [selection,assignment_self,Prepared,regularRows] at h₁ h₂ h₃ h₄
  obtain ⟨a,⟨ha⟩⟩ := seed hf h₃ h₁.1.toSound
  obtain ⟨b,⟨hb⟩⟩ := seed hg h₄ h₂.1.toSound
  exact ⟨(fun i => pick i (a,b)),⟨fun i => by cases i; exact ha; exact hb⟩⟩

theorem Dyadic.change {q' : Points} (h : Dyadic T w ℓ) (ht : T.Fine)
    (P : Seeds T N f g q r₀) (hs : ∀ k, 10*T.H ≤ s k)
    (he : Same (Recipe.Config.scope ℓ w)ᶜ (group q).2 (group q').2)
    (hc : (group q').1 = (group q).1)
    (hw : Wins (fun i => (P i).data) T.S T.H T.e w s (group q).2 (group q').2)
    (ho : Every w (Prepared T.S N) (replace w.hole q U))
    (hn : Every w (Prepared T.S N) (replace w.hole q' U))
    (hl : Every w (regularRows T) (replace w.hole q U)) (i j : Bool) :
    Change (P i) (P j) s (placed w i j (group q).2 U) (placed w i j (group q').2 U) := by
  have hu := hn i j
  simp only [Prepared,selection,replace,group_pack,hc] at hu
  refine ⟨ht,hl i j,(ho i j).2,hu.2,(ho i j).1.toSound,hu.1.toSound,hs,
    h.retain he U i j (.inl le_rfl),h.retain he U i j (.inr (.inl le_rfl)),
    fun _ _ ha hb => h.retain he U i j (.inr (.inr ⟨ha,hb⟩)),
    fun _ _ ha => h.outer ha,fun m _ hx => h.far m hx,
    fun _ _ ha hb hc _ hm hn _ hx => h.inner ha hb hc hm hn hx,?_,?_,?_,?_⟩
  · exact h.restore_outcome (.inl (by linarith only [T.real_pos,T.gate_le])) U (hw i j .negOuter)
  · exact h.restore_outcome (.inl T.after) U (hw i j .negInner)
  · exact h.restore_outcome (.inr T.before) U (hw i j .posInner)
  · exact h.restore_outcome (.inr (by linarith only [T.real_pos,T.gate_le])) U (hw i j .posOuter)

end
end KPZ.Matching
