module

public import KPZ.JointLaw.Grid.Rates

@[expose] public section

namespace KPZ.JointLaw

open MeasureTheory Filter Set Profiles Drift Intrinsic KPZDirectedLandscape

theorem branch_bound {σ : LineLaw} {Q P : FieldLaw}
    (hq : Normalized σ Q) (hp : Normalized σ P) (hs : Flat.Growth σ)
    (ha : Reference.Approximation Q) : BranchBound σ Q P := by
  intro a b hab hb
  obtain ⟨k,hk⟩ := Branch.prepared hq hp hs ha hab hb
  filter_upwards [Branch.parameters k] with m hm
  filter_upwards [hm,hk] with u hw hu τ θ hτ hθ p q y hp' hq' hy hpq
  obtain ⟨D,B,hD,hD',hB,ho,hc⟩ := hu
  obtain ⟨r,t,n,hw,he⟩ := hw
  exact (Branch.assembled hq hp hs ha hw hp' hD hD' hB
    (ho τ hτ p q hp' hq' hpq) (hc θ hθ y hy)).mono he

end KPZ.JointLaw
