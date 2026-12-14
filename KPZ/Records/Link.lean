module

public import KPZ.Records.Connector

@[expose] public section

namespace KPZ.Records

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

def cut (rs : List History) (a d : ℕ) := (rs.drop a).take (d-a)

structure Link (rs : List History) (c b R m : ℝ) (a d : ℕ) (x y : ℤ) (e : ℝ) : Prop where
  order : a ≤ d
  within : d ≤ rs.length
  cross : ∃ k, Cross (c+b*a) b R (cut rs a d) x y k ∧
    (profile b - m*b)*((d:ℝ)-a) - e ≤ (k:ℝ) + (-m)*((y:ℝ)-x)

variable {rs : List History} {a d u v : ℕ} {c b R S m e f p q : ℝ} {x y z w : ℤ}

theorem cut_length (hd : d ≤ rs.length) : (cut rs a d).length = d-a := by
  rw [cut,List.length_take,List.length_drop,min_eq_left (by omega)]

theorem cut_append (rs : List History) (ha : a ≤ d) (hd : d ≤ v) :
    cut rs a d ++ cut rs d v = cut rs a v := by
  rw [cut,cut,cut,show v-a = d-a+(v-d) by omega,List.take_add,List.drop_drop,Nat.add_sub_of_le ha]

theorem cut_center (c b : ℝ) (ha : a ≤ d) (hd : d ≤ rs.length) :
    c+b*a+b*(cut rs a d).length = c+b*d := by
  rw [cut_length hd,Nat.cast_sub ha]
  ring

theorem Link.weaken (h : Link rs c b R m a d x y e) (he : e ≤ f) :
    Link rs c b R m a d x y f := by
  obtain ⟨k,hk,he'⟩ := h.cross
  exact ⟨h.order,h.within,k,hk,le_trans (sub_le_sub_left he _) he'⟩

theorem Link.append (h : Link rs c b R m a d x y e) (g : Link rs c b R m d v y z f) :
    Link rs c b R m a v x z (e+f) := by
  obtain ⟨k,hk,h1⟩ := h.cross
  obtain ⟨l,hl,h2⟩ := g.cross
  rw [← cut_center c b h.order h.within] at hl
  have hp := hk.append hl
  rw [cut_append _ h.order g.order] at hp
  exact ⟨h.order.trans g.order,g.within,k+l,hp,by rw [Nat.cast_add]; linarith⟩

theorem fast_extend (h : Link rs c b R m u a w x e) (g : Link rs c b R m d v y z f)
    (had : a ≤ d) (hS : S ≤ R) (hq : q+e+f ≤ p)
    {k : ℕ} (hk : Cross (c+b*a) b S (cut rs a d) x y k)
    (hs : (profile b-m*b)*((d:ℝ)-a)+p < (k:ℝ)+(-m)*((y:ℝ)-x)) :
    Fast (c+b*u) b R (-m) ((profile b-m*b)*((v:ℝ)-u)+q) (cut rs u v) := by
  obtain ⟨l,hl,h1⟩ := h.cross
  obtain ⟨r,hr,h2⟩ := g.cross
  have hk' : Cross (c+b*a) b R (cut rs a d) x y k := hk.widen (by intro i _; simpa using hS)
  rw [← cut_center c b h.order h.within] at hk'
  have hp := hl.append hk'
  rw [cut_append _ h.order had] at hp
  rw [← cut_center c b (h.order.trans had) (g.order.trans g.within)] at hr
  have hp' := hp.append hr
  rw [cut_append _ (h.order.trans had) g.order] at hp'
  exact ⟨w,z,l+k+r,hp',by push_cast; linarith⟩

theorem Link.wait (ha : a ≤ d) (hd : d ≤ rs.length)
    (hx : x ∈ band (c+b*a) R) (hy : x ∈ band (c+b*d) R)
    (he : (profile b - m*b)*((d:ℝ)-a) ≤ e) :
    Link rs c b R m a d x x e := by
  refine ⟨ha,hd,0,⟨hx,?_,Leg.wait _ _⟩,by simp; linarith⟩
  rwa [cut_center c b ha hd]

def marker (c b r : ℝ) (i : ℕ) := ⌊c+b*i+r⌋

theorem marker_band (c b r : ℝ) (i : ℕ) : marker c b r i ∈ band (c+b*i+r) 1 := by
  rw [marker,mem_band,abs_le]
  constructor <;> linarith [Int.floor_le (c+b*i+r),Int.lt_floor_add_one (c+b*i+r)]

theorem marker_band_wide {s r : ℝ} (c b : ℝ) (i : ℕ) (hs : 1 ≤ s) (hr : |r| ≤ 8*s) :
    marker c b r i ∈ band (c+b*i) (9*s) :=
  band_subset (by rw [add_sub_cancel_left]; linarith) (marker_band _ _ _ _)

theorem marker_eq (c b : ℝ) (i : ℕ) (x : ℤ) :
    marker c b ((x:ℝ) - (c+b*i)) i = x := by
  rw [marker,add_sub_cancel,Int.floor_intCast]


theorem Connector.link {s r : ℝ} {i l : ℕ}
    (h : Connector (c+b*i) b s R l ((rs.drop i).take l))
    (hr : |r| ≤ 8*s) (hR : R ≤ s) (hl : i+l ≤ rs.length) :
    Link rs c b (9*s) m i (i+l) (marker c b r i) (marker c b r (i+l)) (R + 2*|m|) := by
  let x := marker c b r i
  let y := marker c b r (i+l)
  have hx : x ∈ band (c+b*i+r) 1 := marker_band _ _ _ _
  have hy : y ∈ band (c+b*i+b*l+r) 1 := by
    rw [show c+b*i+b*l = c+b*((i+l:ℕ):ℝ) by push_cast; ring]
    exact marker_band _ _ _ _
  obtain ⟨k,hk,he⟩ := h r hr x hx y hy
  refine ⟨Nat.le_add_right _ _,hl,k,?_,?_⟩
  · rw [cut,Nat.add_sub_cancel_left]
    apply hk.widen
    intro j _
    rw [show c+b*i+r+b*j-(c+b*i+b*j) = r by ring]
    linarith
  · rw [mem_band,abs_le] at hx hy
    have ht : |(y:ℝ)-x-b*l| ≤ 2 := abs_le.mpr (by constructor <;> linarith)
    have hm : m*((y:ℝ)-x-b*l) ≤ |m| * 2 :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg _))
    rw [Nat.cast_add]
    change _ ≤ (k:ℝ)+(-m)*((y:ℝ)-x)
    linarith

end
end KPZ.Records
