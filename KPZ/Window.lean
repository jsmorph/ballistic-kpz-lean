module

public import KPZ.Sampling
public import KPZ.Split

@[expose] public section

namespace KPZ

open Real Filter
noncomputable section

def fromSite (i x : ℤ) (k : ℕ) : Target where
  hit r := ∃ w, Path r i w ∧ disp w = x ∧ k ≤ score w
  mono := by
    rintro r s h ⟨w,p,e,hk⟩
    obtain ⟨q,pq,eq,sq,_⟩ := p.insert h
    rw [endpoint_disp,endpoint_disp] at eq
    exact ⟨q,pq,(add_left_cancel eq).trans e,hk.trans sq⟩

theorem fromSite_reachable (i x : ℤ) (k : ℕ) : (fromSite i x k).Reachable := by
  obtain ⟨r,⟨w,p,e,s⟩,_⟩ := point_word x k
  exact Target.reachable_of_word (w := r.map (Equiv.addRight i))
    ⟨w,by simpa using p.shift i,e,s⟩

theorem fromSite_mean (i x : ℤ) (k : ℕ) : (fromSite i x k).meanTime = mu x k := by
  apply le_antisymm
  · apply (point_reachable x k).relabel_le (Equiv.addRight i)
    rintro r ⟨w,p,e,s⟩
    exact ⟨w,by simpa using p.shift i,e,s⟩
  · apply (fromSite_reachable i x k).relabel_le (Q := point x k) (Equiv.addRight (-i))
    rintro r ⟨w,p,e,s⟩
    exact ⟨w,by simpa using p.shift (-i),e,s⟩

theorem sublist_segment {a b : ℕ} {u v w : History} (ha : a ≤ u.length)
    (hb : u.length + v.length ≤ a + b) : v.Sublist (segment a b (u ++ v ++ w)) := by
  let r := segment a b (u ++ v ++ w)
  have he : (r.drop (u.length-a)).take v.length = v := by
    unfold r segment
    rw [List.drop_take,List.take_take,List.drop_drop,Nat.add_sub_of_le ha,
      min_eq_left (by omega),List.append_assoc,List.drop_left,List.take_left]
  exact (show v.Sublist (r.drop (u.length-a)) by
    simpa only [he] using List.take_sublist v.length (r.drop (u.length-a))).trans
      (List.drop_sublist _ _)

theorem grid_cover {T N : ℕ} (hN : 0 < N) {u v w : History}
    (hl : (u ++ v ++ w).length = T*N) :
    ∃ a b : ℕ, a+b ≤ T ∧ v.Sublist (segment (a*N) (b*N) (u ++ v ++ w)) ∧
      (b : ℝ) ≤ v.length / (N : ℝ) + 2 := by
  simp only [List.length_append] at hl
  let a := u.length / N
  let c := w.length / N
  have ha : a*N ≤ u.length := Nat.div_mul_le_self _ _
  have hc : c*N ≤ w.length := Nat.div_mul_le_self _ _
  have h : a+c ≤ T := Nat.le_of_mul_le_mul_right (by rw [add_mul]; omega) hN
  let b := T - (a+c)
  have he : a*N + b*N + c*N = T*N := by
    rw [← add_mul,← add_mul,show a+b+c = T by unfold b; omega]
  refine ⟨a,b,Nat.le_of_mul_le_mul_right (by rw [add_mul,← he]; omega) hN,sublist_segment ha (by omega),?_⟩
  have hu : u.length < a*N+N := Nat.lt_div_mul_add hN
  have hw : w.length < c*N+N := Nat.lt_div_mul_add hN
  have hb : b*N ≤ v.length + 2*N := by omega
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [← sub_le_iff_le_add,le_div_iff₀ hp,sub_mul,sub_le_iff_le_add]
  exact_mod_cast hb

abbrev Test := ℕ × ℕ × ℤ × ℤ × ℕ

def tests (T D : ℕ) : Finset Test :=
  (Finset.range (T+1) ×ˢ Finset.range (T+1) ×ˢ Finset.Icc (-(D:ℤ)) D ×ˢ
    Finset.Icc (-(D:ℤ)) D ×ˢ Finset.range (D+1)).filter fun p => p.1 + p.2.1 ≤ T

theorem mem_tests {T D a b : ℕ} {i x : ℤ} {k : ℕ} :
    (a,b,i,x,k) ∈ tests T D ↔ a+b ≤ T ∧ i.natAbs ≤ D ∧ x.natAbs ≤ D ∧ k ≤ D := by
  simp only [tests,Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_Icc]
  omega

theorem card_tests (T D : ℕ) :
    (tests T D).card ≤ (T+1)*((T+1)*((2*D+1)*((2*D+1)*(D+1)))) := by
  apply (Finset.card_filter_le _ _).trans
  simp only [Finset.card_product,Finset.card_range,Int.card_Icc,
    show ((D : ℤ)+1 - -D).toNat = 2*D+1 by omega]
  exact le_rfl

def fails (N : ℕ) (H : ℝ) (p : Test) (r : History) : Prop :=
  let (a,b,i,x,k) := p
  (fromSite i x k).hit (segment (a*N) (b*N) r) ∧ (b : ℝ) + H < mu x k

def passes (N T D : ℕ) (H : ℝ) (r : History) : Prop :=
  ∀ p ∈ tests T D, ¬fails N H p r

theorem passes.piece {N T D : ℕ} {H : ℝ} {u v w : History} (hN : 0 < N)
    (hl : (u ++ v ++ w).length = T*N) (h : passes N T D H (u ++ v ++ w))
    {i : ℤ} {q : List Move} (p : Path v i q) (hi : i.natAbs ≤ D) (hq : q.length ≤ D) :
    mu (disp q) (score q) ≤ v.length / (N : ℝ) + 2 + H := by
  obtain ⟨a,b,ht,hs,hb⟩ := grid_cover hN hl
  have hd := decision_bound 0 q
  simp only [sub_zero,← show disp q = endpoint 0 q from rfl] at hd
  have hm : (a,b,i,disp q,score q) ∈ tests T D := mem_tests.mpr ⟨ht,hi,by omega,by omega⟩
  have hp := (fromSite i (disp q) (score q)).mono hs ⟨q,p,rfl,le_rfl⟩
  exact le_trans (le_of_not_gt fun he => h _ hm ⟨hp,he⟩) (add_le_add hb le_rfl)

theorem passes.half {N T D : ℕ} {H : ℝ} {r : History} (hN : 0 < N)
    (hl : r.length = T*N) (h : passes N T D H r) (hd : depth r 0 ≤ D)
    {x : ℤ} {k : ℕ} (hit : (point (2*x) (2*k)).hit r) :
    2 * mu x k ≤ T + 6 + 3*H := by
  obtain ⟨w,p,hx,hk⟩ := hit
  obtain ⟨a,b,c,u,v,z,rfl,rfl,pa,pb,pc,hv,he,sv,su⟩ := p.half hx hk
  have hlen := p.le_depth.trans hd
  simp only [List.length_append] at hlen
  have hu : (disp u).natAbs ≤ D := by
    have h₁ := decision_bound 0 u
    unfold disp
    omega
  have hv' : (disp u + disp v).natAbs ≤ D := by
    have h₁ := decision_bound 0 (u ++ v)
    change (disp (u ++ v) - 0).natAbs + score (u ++ v) ≤ _ at h₁
    rw [disp_append,List.length_append] at h₁
    omega
  have h₁ := passes.piece (u := []) (v := a) (w := b ++ c) hN
    (by simpa [List.append_assoc] using hl) (by simpa [List.append_assoc] using h)
    pa (by simp) (by omega)
  have h₂ := passes.piece hN hl h pb hu (by omega)
  have h₃ := passes.piece (u := a ++ b) (v := c) (w := []) hN (by simpa using hl)
    (by simpa using h) pc hv' (by omega)
  rw [hv] at h₂
  have heq : a.length / (N : ℝ) + b.length / (N : ℝ) + c.length / (N : ℝ) = T := by
    simp only [List.length_append] at hl
    rw [← add_div,← add_div,← Nat.cast_add,← Nat.cast_add,hl,Nat.cast_mul,
      mul_div_cancel_right₀ _ (by positivity)]
  have hm := mu_subadd (disp u) (disp z) (score u) (score z)
  rw [he] at hm
  linarith [mu_mono x sv,mu_mono x su]

def testTarget (p : Test) := fromSite p.2.2.1 p.2.2.2.1 p.2.2.2.2

theorem tests_feasible (T D : ℕ) :
    ∀ᶠ B : Box in atTop, ∀ p ∈ tests T D, (testTarget p).Feasible B :=
  (eventually_all_finset (tests T D)).mpr fun _ _ => (fromSite_reachable _ _ _).eventually

theorem chance_fails {T D : ℕ} {B : Box} {H : ℝ} (hH : 0 < H)
    (p : Test) (hp : p ∈ tests T D) (h : (testTarget p).Feasible B) :
    chance B (T*B.card) (fails B.card H p) ≤ exp (-(H^2) / (4*(2*D+H))) := by
  obtain ⟨a,b,i,x,k⟩ := p
  obtain ⟨ht,_,hx,hk⟩ := mem_tests.mp hp
  change (fromSite i x k).Feasible B at h
  by_cases he : (b : ℝ) + H < mu x k
  · have hs : a*B.card + b*B.card ≤ T*B.card := by
      rw [← add_mul]; exact Nat.mul_le_mul_right _ ht
    have hu : mu x k ≤ 2*(D : ℝ) := by
      apply (mu_upper _ _).trans
      rw [two_mul]
      exact add_le_add (Nat.cast_le.mpr hx) (Nat.cast_le.mpr hk)
    apply le_trans (chance_mono (F := fun r =>
      (fromSite i x k).hit (segment (a*B.card) (b*B.card) r)) (fun _ _ hm => hm.1))
    rw [chance_segment h.1 hs]
    apply (h.chance_early b hH he.le (by rw [← fromSite_mean i]; exact h.meanTime_le)).trans
    apply exp_monotone
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _)
      (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (mu_nonneg _ _) hH))
      (by linarith)
  · simp [chance,mark,fails,he,(exp_pos _).le]

end
end KPZ
