module

public import KPZ.Response.BandRange
public import KPZ.Response.BandPreparation

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

variable {R : ℕ} {x c z : ℤ} {t : ℝ≥0} {w : List Move}

private theorem translate (hz : z ∈ window c (4*R)) :
    ∃ i : Shift, ∀ x ∈ window c (4*R), z ≤ x → x ≤ z+R → x ∈ window (column c R i) R := by
  rw [mem_window] at hz
  rcases R.eq_zero_or_pos with rfl|hR
  · exact ⟨⟨0,by simp⟩,fun _ hx _ _ => by simpa [column] using hx⟩
  have hr : 0 < (R:ℤ) := by exact_mod_cast hR
  let i := (z-c+R)/(R:ℤ)
  have hl : -3 ≤ i := (Int.le_ediv_iff_mul_le hr).mpr (by omega)
  rcases le_or_gt i 3 with hi|hi
  · have h₁ : i*R ≤ z-c+R := Int.ediv_mul_le _ hr.ne'
    have h₂ : z-c+R < (i+1)*(R:ℤ) := Int.lt_ediv_add_one_mul_self _ hr
    rw [add_mul,one_mul] at h₂
    refine ⟨⟨i,mem_window.mpr (by omega)⟩,?_⟩
    intro x _ h h'
    rw [mem_window,column]
    dsimp only
    omega
  · have h₁ : 4*(R:ℤ) ≤ z-c+R := (Int.le_ediv_iff_mul_le hr).mp (by omega)
    refine ⟨⟨3,by decide⟩,?_⟩
    intro x hx h h'
    rw [mem_window,column]
    rw [mem_window] at hx
    dsimp only
    omega

theorem cover (hi : inside (outer t c) x w)
    (hd : ∀ r q : List Move, r <+: w → q <+: w →
      |(endpoint x q:ℝ)-endpoint x r| < spatialWidth t) :
    ∃ i : Shift, inside (window (column c (radius t) i) (radius t)) x w := by
  classical
  let A := (outer t c).filter (fun z => ∃ r : List Move, r <+: w ∧ endpoint x r = z)
  have ha : A.Nonempty :=
    ⟨x,Finset.mem_filter.mpr ⟨hi.start,[],List.nil_prefix,rfl⟩⟩
  obtain ⟨hz,r,hr,hr'⟩ := Finset.mem_filter.mp (A.min'_mem ha)
  obtain ⟨i,hj⟩ := translate hz
  refine ⟨i,KPZ.Range.inside_of_prefix fun q v he => ?_⟩
  have hq : q <+: w := ⟨v,he.symm⟩
  have hx := inside.cut (u := q) (v := v) (he ▸ hi)
  have h₁ : A.min' ha ≤ endpoint x q := A.min'_le _
    (Finset.mem_filter.mpr ⟨hx,q,hq,rfl⟩)
  have h₂ := hd r q hr hq
  rw [hr'] at h₂
  have h₃ : (endpoint x q - A.min' ha).natAbs ≤ radius t :=
    Nat.le_floor (by simpa using h₂.le)
  exact hj _ hx h₁ (by omega)

variable {u v a b H L : ℝ} {S : Set ℝ} {B : Box} {y y' : Input}

theorem Margin.cover_gain (h : Margin S (outer t c) u v (spatialWidth t) L y)
    (hm : Mesh S y) (hy : Regular y) (hy' : Regular y') (hyy : y' ≤ y) (hl : 0 ≤ L)
    (ha : a ∈ S) (hb : b ∈ S) (hu : u ≤ a) (hab : a ≤ b) (ht : b ≤ v)
    (hB : B ⊆ outer t c) (hH : 0 < H) (hp : read y' a b B ∈ gain B (speed*(b-a)+H)) :
    ∃ i : Shift, let E := window (column c (radius t) i) (radius t)
      read y' a b E ∈ gain E (speed*(b-a)+H) := by
  obtain ⟨x,w,hp',_,he,hs⟩ := hp
  obtain ⟨q,hq,heq,hq',hi⟩ := insert_path hp' (hy'.read_sublist hy hyy a b B)
  have hc : inside B x q := Force.confined B
    (by rwa [(hy.consistent a b) B B (Finset.Subset.refl _)]) (heq.symm ▸ he)
  have ho : inside (outer t c) x q :=
    KPZ.Range.inside_of_prefix fun r s hr => hB (inside.cut (u := r) (v := s) (hr ▸ hc))
  have hg : 0 < earned a b q := by
    unfold earned
    linarith only [hH,hs,show (score w:ℝ) ≤ score q from Nat.cast_le.mpr hq']
  obtain ⟨i,hi'⟩ := cover ho (fun _ _ => h.diameter hm hl ha hb hu hab ht hB hc hq hg)
  have hi'' := hi _ hi'
  have hc' := (hi B hc).segment (hy'.consistent a b) hp'
  exact ⟨i,x,w,hc'.at_box (hy'.consistent a b) hi'',hi''.start,hi''.endpoint_mem,hs⟩

theorem Margin.cover_relaxed (h : Margin S (outer t c) u v (spatialWidth t) L y)
    (hm : Mesh S y) (hy : Regular y) (hy' : Regular y') (hyy : y' ≤ y) (hl : 0 ≤ L)
    (huv : u ≤ v) (hS : ∀ a : ℚ, project u v a ∈ S)
    (hB : B ⊆ outer t c) (hH : 0 < H) (hp : y' ∈ relaxed u v B H) :
    ∃ i : Shift, y' ∈ relaxed u v (window (column c (radius t) i) (radius t)) H := by
  obtain ⟨a,b,hab,hp'⟩ := hp
  obtain ⟨i,hi⟩ := h.cover_gain hm hy hy' hyy hl (hS a) (hS b)
    (le_max_left _ _) hab (max_le huv (min_le_left _ _)) hB hH hp'
  exact ⟨i,a,b,hab,hi⟩

theorem Margin.cover_paired {E : Box} (h : Margin S (outer t c) u v (spatialWidth t) L y)
    (hm : Mesh S y) (hy : Regular y) (hl : 0 ≤ L)
    (huv : u ≤ v) (hS : ∀ a : ℚ, project u v a ∈ S)
    (hB : B ⊆ outer t c) (hE : E ⊆ outer t c) (hH : 0 < H)
    (hp : y ∈ paired u v B E H H) :
    y ∈ separated u v (column c (radius t)) (radius t) H := by
  classical
  let W := fun i => window (column c (radius t) i) (radius t)
  by_contra hn
  have hf (i : Shift × Shift) : y ∉ paired u v (W i.1) (W i.2) H H :=
    fun he => hn (Set.mem_iUnion.mpr ⟨i,he⟩)
  simp only [paired,Set.mem_iInter,not_forall] at hf
  choose n hn' using hf
  obtain ⟨m,hm'⟩ := exists_nat_one_div_lt hH
  let N := max m (Finset.univ.sup n)
  have h₁ : 0 < lower H N := lt_of_lt_of_le (sub_pos.mpr hm') (lower_mono H (le_max_left _ _))
  obtain ⟨⟨r,q⟩,⟨hr,hq⟩,hr',hq',hle⟩ := Set.mem_iInter.mp hp N
  obtain ⟨i,hi⟩ := h.cover_relaxed hm hy hr'
    ((le_add_of_nonneg_right zero_le).trans hle) hl huv hS hB h₁ hr
  obtain ⟨j,hj⟩ := h.cover_relaxed hm hy hq'
    ((le_add_of_nonneg_left zero_le).trans hle) hl huv hS hE h₁ hq
  have hh : lower H (n (i,j)) ≤ lower H N :=
    lower_mono H ((Finset.le_sup (f := n) (Finset.mem_univ (i,j))).trans (le_max_right _ _))
  exact hn' (i,j) ⟨(r,q),⟨relaxed_antitone _ _ _ hh hi,relaxed_antitone _ _ _ hh hj⟩,
    hr',hq',hle⟩

end Band

end Coordinates

end Response

end
end KPZ
