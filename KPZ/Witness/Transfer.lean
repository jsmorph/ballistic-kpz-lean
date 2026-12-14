module

public import KPZ.Witness.Round

@[expose] public section

namespace KPZ.Witness

open MeasureTheory Filter
open scoped ENNReal
noncomputable section

theorem units_split (d : ℕ) (rs : List History) {i n j m : ℕ} (hi : i ≤ j) (hn : j+m ≤ i+n) :
    ∃ u v, units d n (rs.drop (i*d)) = u ++ units d m (rs.drop (j*d)) ++ v ∧ i+u.length = j := by
  refine ⟨units d (j-i) (rs.drop (i*d)),
    units d (n-(j-i+m)) ((rs.drop (i*d)).drop ((j-i+m)*d)),?_,by rw [units_length]; omega⟩
  conv_lhs => rw [show n = (j-i+m) + (n-(j-i+m)) by omega, units_add, units_add]
  rw [List.drop_drop,← add_mul,Nat.add_sub_of_le hi]

namespace Grid

variable {G : Grid} {z : Label} {x : ℤ} {m K r : ℝ}
  {u v rs : List History} {w : List Mark}

def free (G : Grid) (r m : ℝ) (z : Label) (rs : List History) :=
  FreeFast (G.center z (G.base z)) G.b (6*G.s) m (r/2)
    (units G.d (3*G.L) (rs.drop (G.tick z)))

def rare (G : Grid) (K : ℝ) (z : Label) (rs : List History) :=
  RareAt (G.center z (G.base z + G.L)) G.b K G.s
    (units G.d G.L (rs.drop ((G.base z+G.L)*G.d)))

theorem Within.rare (h : G.Within z u.length x w) (hw : Run x w)
    (ha : u.length = G.tick z + G.span) (hl : w.length = G.span)
    (hk : profile G.b * G.L - K*G.s < gain w) :
    G.rare K z (u ++ w.map Mark.raw ++ v) := by
  let j := G.base z + G.L
  have he : u.length = j*G.d := by rw [ha]; simp [j,tick,span,add_mul]
  have ht : (j+G.L)*G.d = u.length+w.length := by rw [add_mul,he,hl,span]
  have hc := h.cross (v := v) (j := j) (n := G.L) (R := 8*G.s) hw (G.residual_close z j)
    (by linarith [G.hs]) he.ge (by omega) ht.ge (by omega)
  rw [residual,sub_add_cancel] at hc
  refine ⟨x,x+net w,gain w,hc,?_⟩
  rwa [units_length]

theorem Within.free (h : G.Within z u.length x w) (hw : Run x w)
    (hm : m ∈ Set.Icc (slopePlus G.b) (slopeMinus G.b))
    (hr : 4*(profile G.b - m*G.b) ≤ r)
    (he : total (G.fee m) w < -r) : G.free r m z (u ++ w.map Mark.raw ++ v) := by
  obtain ⟨j,n,hj,hn,hl,hl',hu,hu'⟩ := h.round
  obtain ⟨l,t,heq,hj'⟩ := units_split G.d (u ++ w.map Mark.raw ++ v) hj hn
  have hc := h.cross (v := v) (R := 6*G.s) hw (G.residual_close z (G.base z))
    (by linarith [G.hs]) hl hl' hu hu'
  have ha : G.residual z (G.base z) + G.b*j =
      G.center z (G.base z) + G.b*l.length := by
    rw [residual,← hj',Nat.cast_add]
    ring
  rw [ha] at hc
  refine ⟨l,_,t,heq,x,x+net w,gain w,hc,?_⟩
  have htime : (n : ℝ) ≤ G.time w.length + 2 := by
    have hh : n*G.d ≤ w.length + 2*G.d := by rw [add_mul] at hu'; omega
    have hd := G.time_mono hh
    rw [time_add,time_mul,time_mul,Nat.cast_ofNat] at hd
    exact hd
  have hrate := speed_pos.le.trans (support_rate G.hb hm)
  rw [defect,shift] at he
  rw [units_length,Int.cast_add]
  linarith [mul_le_mul_of_nonneg_left htime hrate]

theorem transfer (h : G.Fine K r) (ht : G.test K r z 0 rs) :
    G.free r (slopePlus G.b) z rs ∨ G.free r (slopeMinus G.b) z rs ∨ G.rare K z rs := by
  obtain ⟨u,v,w,x,rfl,hw,hb,he⟩ := ht
  simp only [zero_add] at hb he
  rcases he with he|⟨ha,hl,hk⟩
  · rcases min_lt_iff.mp he with hp|hm
    · exact Or.inl (hb.free hw ⟨le_rfl,slope_order G.hb⟩ h.plus hp)
    · exact Or.inr (Or.inl (hb.free hw ⟨slope_order G.hb,le_rfl⟩ h.minus hm))
  · exact Or.inr (Or.inr (hb.rare hw ha hl hk))

end Grid

end
end KPZ.Witness
