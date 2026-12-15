module

public import KPZ.SelectedPaths.Arms.Attainment

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower Sharp

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω η : Inputs} {g : Grid}
  {i j k t : ℤ} {u v w : Vertex} {q A B h ζ δ ε : ℝ}
  {d e : Wall g} {p : List Vertex}

structure End (g : Grid) where
  wall : Wall g
  seed : Option ℤ

def original (g : Grid) (i k : ℤ) : End g := ⟨common g i k,none⟩

def draw (p : Fin g.rows) (i : ℤ) : End g := ⟨fresh p,some i⟩

namespace End

variable (a : End g)

def supply (ω : Inputs) : Inputs := match a.seed with
  | none => ω
  | some i => ink i ω

def label (c : Setup) : Label c.f := match a.seed with
  | none => c.label true
  | some i => coloured c i true

theorem law (Λ : ℕ) : MeasurePreserving a.supply (inputs Λ) (inputs Λ) := by
  rcases a with ⟨d,_|i⟩
  · exact MeasurePreserving.id _
  exact ink_law _ _

@[simp] theorem bits (ω : Inputs) : (a.supply ω).1 = ω.1 := by
  rcases a with ⟨d,_|i⟩ <;> rfl

theorem supply_shift (p : Point) (ω : Inputs) :
    a.supply (Road.shift p ω) = Road.shift p (a.supply ω) := by
  rcases a with ⟨d,_|i⟩ <;> rfl

theorem agree {x : Point} (he : Agree ω η x) : Agree (a.supply ω) (a.supply η) x := by
  rcases a with ⟨d,_|i⟩
  · exact he
  exact ⟨he.1,funext fun n => congrFun he.2 (code i n)⟩

theorem mean (c : Setup) : (a.label c).road.mean c.Λ ≤ c.β := by
  rcases a with ⟨d,_|i⟩
  · exact c.mean
  exact printed_mean _ _

theorem site (c : Setup) (x : Point) (ω : Inputs) :
    ((a.label c).route x).site ω = ((c.label true).route x).site (a.supply ω) := by
  rcases a with ⟨d,_|i⟩ <;> rfl

theorem value (c : Setup) (x : Point) (u : Vertex) (ω : Inputs) :
    localValue c.Λ c.r (a.label c) x u ω =
      localValue c.Λ c.r (c.label true) x u (a.supply ω) := by
  rcases a with ⟨d,_|i⟩
  · rfl
  exact coloured_value _ _ _ _ _

def tag (c : Setup) (i k : ℤ) (u : Vertex) (ω : Inputs) :=
  a.wall.tag c i k u (a.supply ω)

def Hit (c : Setup) (i k : ℤ) (ω : Inputs) (u : Vertex) :=
  a.wall.Hit c i k (a.supply ω) u

end End

variable {a b : End g}

def toll (c : Setup) (i k : ℤ) (a b : End g) (A B : ℝ) (ω : Inputs) :=
  clipped c i k a.wall b.wall A B (a.supply ω) (b.supply ω)

theorem toll_le (c : Setup) (i k : ℤ) (a b : End g) (A B : ℝ) (ω : Inputs) :
    toll c i k a b A B ω ≤ A := clip_le _ _ _ _ _ _ _ _ _

theorem toll_ge (ha : 0 ≤ A) (hb : 0 ≤ B) (c : Setup) (i k : ℤ) (a b : End g) (ω : Inputs) :
    -B ≤ toll c i k a b A B ω := clip_ge ha hb _ _ _ _ _ _ _

theorem toll_measurable (c : Setup) (i k : ℤ) (a b : End g) (A B : ℝ) :
    Measurable (toll c i k a b A B) :=
  measurable_clip (a.law c.Λ).measurable (b.law c.Λ).measurable _ _ _ _ _ _ _

theorem toll_abs (ha : 0 ≤ A) (hb : 0 ≤ B) (c : Setup) (i k : ℤ) (a b : End g) (ω : Inputs) :
    |toll c i k a b A B ω| ≤ A+B := by
  rw [abs_le]
  constructor <;> linarith only [ha,hb,toll_ge ha hb c i k a b ω,toll_le c i k a b A B ω]

theorem toll_integrable (ha : 0 ≤ A) (hb : 0 ≤ B) (c : Setup) (i k : ℤ) (a b : End g) :
    Integrable (toll c i k a b A B) (inputs c.Λ) :=
  Integrable.of_bound (toll_measurable _ _ _ _ _ _ _).aestronglyMeasurable (A+B)
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact toll_abs ha hb _ _ _ _ _ _)

theorem toll_shift (hg : FrameAt g c) (i k : ℤ) (a b : End g) (A B : ℝ) (ω : Inputs) :
    toll c i k a b A B ω = toll c 0 0 a b A B (Road.shift (place g c i k) ω) := by
  rw [toll,toll,a.supply_shift,b.supply_shift,clip_shift hg]

theorem toll_mean (hg : FrameAt g c) (i k : ℤ) (a b : End g) (A B : ℝ) :
    ∫ ω, toll c i k a b A B ω ∂inputs c.Λ = ∫ ω, toll c 0 0 a b A B ω ∂inputs c.Λ := by
  simp_rw [toll_shift hg i k]
  exact shifted_integral (toll_measurable _ _ _ _ _ _ _) _ _

abbrev Phases (g : Grid) := Fin g.rows × Fin g.rows

def X (c : Setup) (p : Phases g) (ξ : Triple) :=
  minimum c 0 0 (fresh p.1) (fresh p.2) (ξ.1,ξ.2.1) (ξ.1,ξ.2.2)

theorem X_measurable (hg : FrameAt g c) (hp : Passable g c) (p : Phases g) :
    Measurable (X c p) :=
  minimum_measurable hg hp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) _ _ _ _

def pairValue (c : Setup) (p : Phases g) (A B : ℝ) (ξ : Triple) :=
  clipped c 0 0 (fresh p.1) (fresh p.2) A B (ξ.1,ξ.2.1) (ξ.1,ξ.2.2)

theorem pair_eq (hg : FrameAt g c) (hp : Passable g c) (p : Phases g)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (ξ : Triple) :
    pairValue c p A B ξ = max (-B) (min (X c p ξ) A) :=
  clip_eq hg ⟨_,minimum_mem hg hp _ _ _ _ _ _⟩ ha hb

theorem pair_measurable (c : Setup) (p : Phases g) (A B : ℝ) :
    Measurable (pairValue c p A B) :=
  measurable_clip (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) _ _ _ _ _ _ _

theorem toll_pair (hg : FrameAt g c) (p : Phases g) (i k : ℤ) (A B : ℝ) :
    (∫ ω, toll c i k (draw p.1 i) (draw p.2 (i+1)) A B ω ∂inputs c.Λ) =
      ∫ ξ, pairValue c p A B ξ ∂privateLaw c.Λ := by
  rw [toll_mean hg]
  have he := split_law c.Λ (show i ≠ i+1 by omega)
  rw [← he.map_eq,integral_map he.measurable.aemeasurable
    (pair_measurable c p A B).aestronglyMeasurable]
  rfl

end
end KPZ.SelectedPaths.Arms
