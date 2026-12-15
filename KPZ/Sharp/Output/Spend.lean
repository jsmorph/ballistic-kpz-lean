module

public import KPZ.Sharp.Output.Group

@[expose] public section

namespace KPZ.Sharp.Output

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower

def Spend (g : Grid) (c : Setup) (b : ℝ) (ω : Inputs) (a d : Marked) (q : ℝ) :=
  ∃ x p, c.Follows ω a d x p ∧ (∀ v ∈ a.point::p, v ∈ corridor g c b) ∧ x ≤ q

variable {g : Grid} {c : Setup} {b q r : ℝ} {a d e : Marked} {ω η : Inputs}
  {i j : ℤ} {m : Inputs → Marked}

theorem Spend.mono (h : Spend g c b ω a d q) (hu : q ≤ r) : Spend g c b ω a d r := by
  obtain ⟨x,p,hp,hs,ht⟩ := h
  exact ⟨x,p,hp,hs,ht.trans hu⟩

theorem Spend.wait (h : a.point ∈ corridor g c b) : Spend g c b ω a a 0 :=
  ⟨0,[],.wait _ _ _,by simpa,le_rfl⟩

theorem Spend.starts (h : Spend g c b ω a d q) : a.point ∈ corridor g c b := by
  obtain ⟨_,_,_,hv,_⟩ := h
  exact hv _ List.mem_cons_self

theorem Spend.append (h : Spend g c b ω a d q) (k : Spend g c b ω d e r) :
    Spend g c b ω a e (q+r) := by
  obtain ⟨x,p,hp,hs,ht⟩ := h
  obtain ⟨y,l,hl,hu,hv⟩ := k
  refine ⟨_,_,hp.append hl,?_,add_le_add ht hv⟩
  intro v hv
  rw [← List.cons_append,List.mem_append] at hv
  exact hv.elim (hs v) (fun he => hu _ (List.mem_cons_of_mem _ he))

theorem Spend.relabel (h : Spend g c b ω a d q) {a' d' : Marked}
    (ha : a'.point = a.point) (hd : d'.point = d.point) :
    Spend g c b ω a' d' (q + (a'.value-a.value) + (d.value-d'.value)) := by
  obtain ⟨x,p,hp,hs,ht⟩ := h
  exact ⟨_,_,hp.relabel ha hd,by rwa [ha],add_le_add_left (add_le_add_left ht _) _⟩

theorem Spend.shift (h : Spend g c b (later c i ω) a d q) :
    Spend g c b ω (a.shift (slot c i)) (d.shift (slot c i)) q := by
  obtain ⟨x,p,hp,hs,ht⟩ := h
  refine ⟨_,_,hp.shift (x := slot c i),?_,ht⟩
  change ∀ v ∈ (a.point::p).map (fun u => u.shift (slot c i)), _
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  simpa only [corridor,Set.mem_ofPred_eq,slot_across] using hs _ hu

theorem Spend.move (h : Spend g c b (later c i ω) (m (later c i ω))
    (slotMark c m j (later c i ω)) q) :
    Spend g c b ω (slotMark c m i ω) (slotMark c m (i+j) ω) q := by
  rw [add_comm i j,slotMark_add]
  exact h.shift

theorem Spend.transfer (h : Spend g c b ω a d q)
    (he : ∀ v ∈ corridor g c b, ω.1 (cell v).1 (cell v).2 = η.1 (cell v).1 (cell v).2) :
    Spend g c b η a d q := by
  obtain ⟨x,p,hp,hs,ht⟩ := h
  have hw := hp.transfer (η := (η.1,ω.2)) (fun v hv => ⟨he v (hs _ hv),rfl⟩)
  exact ⟨_,_,hw,hs,ht⟩

theorem Spend.chain {K : Inputs → ℝ} (n : ℕ)
    (h : ∀ i : ℕ, i < n → Spend g c b (later c i ω) (m (later c i ω))
      (slotMark c m 1 (later c i ω)) (K (later c i ω))) (hs : (m ω).point ∈ corridor g c b) :
    Spend g c b ω (m ω) (slotMark c m n ω) (∑ i ∈ Finset.range n, K (later c i ω)) := by
  induction n with
  | zero => simpa using (Spend.wait (ω := ω) hs)
  | succ n ih =>
    rw [Nat.cast_succ,Finset.sum_range_succ]
    exact (ih fun i hi => h _ (by omega)).append (h n (by omega)).move

end
end KPZ.Sharp.Output
