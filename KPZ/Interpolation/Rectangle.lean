module

public import KPZ.Interpolation.Weights

@[expose] public section

namespace KPZ.Interpolation

open MeasureTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section

abbrev Quad := ℝ × ℝ × ℝ × ℝ
abbrev Vertex := ℤ × ℤ × ℤ × ℤ

def scale (X T : ℝ) (z : Quad) : Quad :=
  (X*z.1,T*z.2.1,X*z.2.2.1,T*z.2.2.2)

def embed (X T : ℝ) (i : Vertex) : Quad :=
  (i.1/X,i.2.1/T,i.2.2.1/X,i.2.2.2/T)

def Corners (z : Quad) (i : Vertex) :=
  Corner z.1 i.1 ∧ Corner z.2.1 i.2.1 ∧ Corner z.2.2.1 i.2.2.1 ∧ Corner z.2.2.2 i.2.2.2

def rectangle {E : Type*} [AddCommGroup E] [Module ℝ E] (z : Quad) (F : Vertex → E) : E :=
  line z.1 fun i => line z.2.1 fun j => line z.2.2.1 fun k => line z.2.2.2 fun l => F (i,j,k,l)

variable {Ω : Type*} {z z' : Quad} {i j : Vertex} {F G : Vertex → Ω → ℝ}
  {X T C D α : ℝ}

theorem rectangle_embed {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hX : 0 < X) (hT : 0 < T) (F : Vertex → E) (i : Vertex) :
    rectangle (scale X T (embed X T i)) F = F i := by
  simp [rectangle,scale,embed,mul_div_cancel₀ _ hX.ne',mul_div_cancel₀ _ hT.ne']

theorem rectangle_apply (z : Quad) (F : Vertex → Ω → ℝ) (ω : Ω) :
    rectangle z F ω = rectangle z (fun i => F i ω) := rfl

theorem continuous_rectangle (X T : ℝ) (F : Vertex → ℝ) :
    Continuous (fun z => rectangle (scale X T z) F) := by
  have step {g : Quad → ℝ} {f : Quad → ℤ → ℝ}
      (hg : Continuous g) (hf : ∀ i, Continuous (fun t => f t i)) :
      Continuous (fun t => line (g t) (f t)) :=
    continuous_line hg (f := fun i t => f t i) hf
  unfold rectangle scale
  dsimp only
  refine step (by fun_prop) fun i => step (by fun_prop) fun j =>
    step (by fun_prop) fun k => step (by fun_prop) fun l => continuous_const

@[fun_prop] theorem measurable_rectangle [MeasurableSpace Ω] (z : Quad)
    (hF : ∀ i, Measurable (F i)) : Measurable (rectangle z F) := by
  unfold rectangle
  exact measurable_line _ fun i => measurable_line _ fun j => measurable_line _ fun k =>
    measurable_line _ fun l => hF _

theorem rectangle_congr {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f g : Vertex → E} (h : ∀ i, Corners z i → f i = g i) :
    rectangle z f = rectangle z g := by
  have hl (x : ℝ) (u v : ℤ → E) (h : ∀ i, Corner x i → u i = v i) : line x u = line x v := by
    rw [line,line,h _ (Or.inl rfl),h _ (Or.inr rfl)]
  unfold rectangle
  exact hl _ _ _ fun i hi => hl _ _ _ fun j hj => hl _ _ _ fun k hk =>
    hl _ _ _ fun l tl => h _ ⟨hi,hj,hk,tl⟩

end
end KPZ.Interpolation
