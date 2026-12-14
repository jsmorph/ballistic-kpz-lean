module

public import KPZ.Records.Mesh

@[expose] public section

namespace KPZ.Records

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

def Connector (c b s R : ℝ) (l : ℕ) (us : List History) : Prop :=
  ∀ r : ℝ, |r| ≤ 8*s → ∀ x ∈ band (c+r) 1, ∀ y ∈ band (c+b*l+r) 1,
    ∃ k, Cross (c+r) b R us x y k ∧ profile b*l - R ≤ k

def MeshGood (c b C : ℝ) (k L J : ℕ) (rs : List History) : Prop :=
  ∀ j, J ≤ j → j ≤ last k L → ∀ i, mesh L j ∣ i → i + mesh L j ≤ rs.length →
    Connector (c+b*i) b (2^k) (C*(j:ℝ)^2*width k j) (mesh L j) ((rs.drop i).take (mesh L j))

end
end KPZ.Records
