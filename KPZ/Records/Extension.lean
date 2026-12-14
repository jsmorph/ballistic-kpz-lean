module

public import KPZ.Records.Waiting

@[expose] public section

namespace KPZ.Records

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {c b K p C m R u ε : ℝ} {L : ℕ} {rs : List History}

theorem locate (hl : rs.length = 5*L)
    (hf : FreeFast (c+b*L) b R m u ((rs.drop L).take (3*L))) :
    ∃ (a d : ℕ) (x y : ℤ) (k : ℕ), a ≤ d ∧ d ≤ 4*L ∧
      Cross (c+b*a) b R (cut rs a d) x y k ∧
      (profile b-m*b)*((d:ℝ)-a) + u < (k:ℝ)+(-m)*((y:ℝ)-x) := by
  obtain ⟨pre,mid,post,he,x,y,k,hk,hs⟩ := hf
  have hlen := congrArg List.length he
  rw [List.length_take,List.length_drop,hl,List.length_append,List.length_append] at hlen
  have hc : cut rs (L+pre.length) (L+pre.length+mid.length) = mid := by
    have he' := congrArg (fun us => (us.drop pre.length).take mid.length) he
    rw [List.drop_take,List.drop_drop,List.take_take,min_eq_left (by omega),List.append_assoc,
      List.drop_left,List.take_left] at he'
    rwa [cut,Nat.add_sub_cancel_left]
  refine ⟨L+pre.length,L+pre.length+mid.length,x,y,k,by omega,by omega,?_,?_⟩
  · rw [hc,Nat.cast_add,mul_add,← add_assoc]
    exact hk
  · rwa [Nat.cast_add,add_sub_cancel_left]

theorem mesh_lt {k₀ k J : ℕ} (h : Ready b K p k₀ k L) (hj : J ≤ last k L) : mesh L J < L :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) (h.mesh_upper hj)

theorem extension (m : ℝ) (hb : |b| < 1) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ k₀ L, Ready b K p k₀ k L →
      ∀ (c : ℝ) (rs : List History), rs.length = 5*L → MeshGood c b C k L J rs →
        FreeFast (c+b*L) b (6*2^k) m (ε*2^k) ((rs.drop L).take (3*L)) →
        ∃ i n : ℕ, mesh L J ∣ i ∧ mesh L J ∣ n ∧ 0 < n ∧ i+n ≤ 5*L ∧
          Fast (c+b*i) b (9*2^k) (-m) ((profile b-m*b)*n + ε*2^k/2) ((rs.drop i).take n) := by
  filter_upwards [eventual_bounds (b := b) (K := K) (p := p) m hC hε] with J he
  obtain ⟨hJ,hk⟩ := he
  filter_upwards [hk] with k hcost k₀ L h c rs hrs hg hf
  obtain ⟨hj,h₁,h₂,h₃⟩ := hcost k₀ L h
  obtain ⟨a,d,x,y,l,had,hd,hcross,hscore⟩ := locate hrs hf
  have ht (t : ℕ) (ht : t ≤ 4*L) : upperTime (mesh L J) t ≤ rs.length :=
    (upper_le _ _).trans (by have := mesh_lt h hj; omega)
  obtain ⟨w,hw⟩ := (h.endpoints hg hb hC hJ hj h₁ h₂ (ht a (had.trans hd)) hcross.1).1
  have hy := hcross.2.1
  rw [cut_center c b had (by omega)] at hy
  obtain ⟨z,hz⟩ := (h.endpoints hg hb hC hJ hj h₁ h₂ (ht d hd) hy).2
  let i := lowerTime (mesh L J) a
  let v := upperTime (mesh L J) d
  have hiv : i < v := lt_of_le_of_lt ((lower_le _ _).trans had) (lt_upper d (mesh_pos _ _))
  refine ⟨i,v-i,dvd_lower _ _,Nat.dvd_sub (dvd_upper _ _) (dvd_lower _ _),by omega,?_,?_⟩
  · rw [Nat.add_sub_of_le hiv.le,← hrs]
    exact ht d hd
  · rw [Nat.cast_sub hiv.le]
    exact fast_extend hw hz had (by gcongr; norm_num) (by linarith) hcross hscore

end
end KPZ.Records
