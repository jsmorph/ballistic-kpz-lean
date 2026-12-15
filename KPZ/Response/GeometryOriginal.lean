module

public import KPZ.Response.GeometryLocal
public import KPZ.Response.CenterFrame

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Geometry

open Band

open Coarse

def horizons (S : Set ℝ) (c : Center) (N : ℝ≥0) :=
  Band.cuts (insert (-c.2) (insert ((N:ℝ)-c.2) S))

def value (J : Prizes) (N : ℝ≥0) (c : Center) (y : Input) :=
  J.free (KPZ.join (cuts N (c,y))) - speed*N

def source (J : Prizes) (c : Center) (i : ℤ) := J.site i - c.1

def total (J : Prizes) (N : ℝ≥0) (c : Center) (i : ℤ) (w : List Move) :=
  J.reward i + earned (-c.2) (N-c.2) w

def Near (J : Prizes) (N : ℝ≥0) (c : Center) (y : Input) (L : ℝ) (i : ℤ) (w : List Move) :=
  i ∈ J.indices ∧ Segment (read y (-c.2) (N-c.2)) (source J c i) w ∧
    value J N c y ≤ total J N c i w + L

def Position (y : Input) (u : ℝ) (x : ℤ) (w : List Move) (a : ℝ) (i : ℤ) :=
  ∃ p q, w = p++q ∧ Segment (read y u a) x p ∧ endpoint x p = i

def Visits (S : Set ℝ) (y : Input) (c : Center) (r : ℝ≥0) (x : ℤ) (w : List Move) :=
  ∃ a ∈ S, |a| ≤ (r:ℝ)/16 ∧ ∃ i, Position y (-c.2) x w a i ∧ NearZero r 1 i

def Restricted (y : Input) (c : Center) (N r : ℝ≥0) (D : ℝ) (x : ℤ) (w : List Move) :=
  ∃ i f, Part y (-c.2) (-8*r) (8*r) (N-c.2) x w i f ∧ Boxed r D i f

structure Maximal (J : Prizes) (N : ℝ≥0) (c : Center) (y : Input) (L : ℝ) : Prop where
  upper : ∀ ⦃i w⦄, i ∈ J.indices → Segment (read y (-c.2) (N-c.2)) (source J c i) w →
    total J N c i w ≤ value J N c y
  attained : ∃ i w, Near J N c y 0 i w
  option : ∀ ⦃i p j k q⦄, i ∈ J.indices →
    Segment (read y (-c.2) 0) (source J c i) p →
    Allowed 0 (endpoint (source J c i) p) j k → Segment (read y 0 (N-c.2)) j q →
    J.reward i + earned (-c.2) 0 p + k + earned 0 (N-c.2) q ≤ value J N c y + L

structure Witness (J : Prizes) (N : ℝ≥0) (c : Center) (y : Input) (L : ℝ) (z : ℤ) where
  index : ℤ
  front : List Move
  back : List Move
  first : Segment (read y (-c.2) 0) (source J c index) front
  last : Segment (read y 0 (N-c.2)) z back
  finish : endpoint (source J c index) front = z
  near : Near J N c y L index (front++back)

def Witnesses (e : Experiment) (N : ℝ≥0) (c : Center) (y : Input) (L : ℝ) :=
  ∃ (A : Witness e.A N c y L 0) (B : Witness e.B N c y L 1),
    Apart (read y (-c.2) 0) (source e.A c A.index) A.front (source e.B c B.index) B.front

structure Global (S : Set ℝ) (y : Input) (c : Center) (N r : ℝ≥0) (τ : ℝ)
    (μ : Modulus) (J : Prizes) : Prop where
  range : ∀ ⦃i w⦄, Near J N c y (beta r) i w → Visits S y c r (source J c i) w →
    Restricted y c N r (μ.C 1) (source J c i) w
  cost : ∀ ⦃i w⦄, Near J N c y (beta r) i w → Visits S y c r (source J c i) w →
    ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → -8*(r:ℝ) ≤ a → a ≤ b → b ≤ 8*(r:ℝ) →
    ∀ ⦃x f⦄, Part y (-c.2) a b (N-c.2) (source J c i) w x f → |earned a b f| ≤ μ.C 1*beta r
  motion : ∀ ⦃ε⦄, τ ≤ ε → ε ≤ 1 →
    ∀ ⦃i w⦄, Near J N c y (beta r) i w → Visits S y c r (source J c i) w →
    ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → -8*(r:ℝ) ≤ a → a ≤ b → b ≤ 8*(r:ℝ) →
    b-a ≤ μ.δ 1 ε*r → ∀ ⦃x f⦄, Part y (-c.2) a b (N-c.2) (source J c i) w x f →
      |(endpoint x f:ℝ)-x| ≤ ε*spatialWidth r

structure Meeting (S : Set ℝ) (y : Input) (c : Center) (N r : ℝ≥0)
    (D ξ ξ' w₀ : ℝ) (J : Prizes) : Prop where
  meet : ∀ ⦃i w j v⦄, Near J N c y (ξ*beta r) i w → Near J N c y (ξ*beta r) j v →
    Restricted y c N r D (source J c i) w → Restricted y c N r D (source J c j) v →
    ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → -4*(r:ℝ) ≤ a → (r:ℝ)/16 ≤ b-a → b ≤ 4*(r:ℝ) →
    ∀ ⦃x f z g⦄, Part y (-c.2) a b (N-c.2) (source J c i) w x f →
      Part y (-c.2) a b (N-c.2) (source J c j) v z g → ¬Apart (read y a b) x f z g
  diameter : ∀ ⦃i w j v⦄, Near J N c y (ξ'*beta r) i w → Near J N c y (ξ'*beta r) j v →
    Restricted y c N r D (source J c i) w → Restricted y c N r D (source J c j) v →
    ∀ ⦃x z⦄, Position y (-c.2) (source J c i) w 0 x → Position y (-c.2) (source J c j) v 0 z →
      |(x:ℝ)-z| ≤ w₀/10*spatialWidth r

structure Original (S : Set ℝ) (y : Input) (c : Center) (N r : ℝ≥0) (τ : ℝ)
    (μ : Modulus) (D ξ ξ' w₀ : ℝ) (e : Experiment) : Prop where
  sampled : Annulus.Sampled (horizons S c N) y
  cuts : ∀ q : ℚ, (q:ℝ)*r ∈ S
  before : 8*(r:ℝ) ≤ c.2
  after : 8*(r:ℝ) ≤ N-c.2
  witnesses : Witnesses e N c y (τ*beta r)
  maximum : ∀ ⦃J⦄, J = e.A ∨ J = e.B → Maximal J N c y (τ*beta r)
  global : ∀ ⦃J⦄, J = e.A ∨ J = e.B → Global S y c N r τ μ J
  meeting : ∀ ⦃J⦄, J = e.A ∨ J = e.B → Meeting S y c N r D ξ ξ' w₀ J

theorem horizons_start (S : Set ℝ) (c : Center) (N : ℝ≥0) :
    -c.2 ∈ horizons S c N := Band.subset_cuts _ (Set.mem_insert _ _)

theorem horizons_stop (S : Set ℝ) (c : Center) (N : ℝ≥0) :
    (N:ℝ)-c.2 ∈ horizons S c N := Band.subset_cuts _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

theorem horizons_subset (S : Set ℝ) (c : Center) (N : ℝ≥0) :
    S ⊆ horizons S c N :=
  (Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans (Band.subset_cuts _))

theorem sampled_horizons {S : Set ℝ} (hS : S.Countable) (c : Center) (N : ℝ≥0) :
    ∀ᵐ y ∂law, Annulus.Sampled (horizons S c N) y :=
  Annulus.sampled ((hS.insert _).insert _)

end Geometry

end Coordinates

end Response

end
end KPZ
