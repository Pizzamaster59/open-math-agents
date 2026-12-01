import OMAReductions.R_Erdos23_erdos_23_R2

/-!
Four cut estimates for the middle-density step of Erdős problem 23.
A proper four-coloring partitions the edges over three cuts. A proper
six-coloring gives ten cuts in which each edge is uncut four times.
The five-bit labeling gives five cuts in which each edge is uncut at most once.

For any two roots, the union of their neighborhoods induces a bipartite
graph. Its edges are counted by the length-three walks between the roots.
Prescribing opposite sides on the core and averaging over the remaining
vertices cuts every core edge and half the other edges on average.
-/

namespace OMA.R_Erdos23_erdos_23_R2_H1_R2

open SimpleGraph Finset
open OMA.R_Erdos23_erdos_23_R2 (same_mk)
open scoped Classical

/-- In the lower range the remaining graph needs at least five colors.
At the sparse end it must need at least seven colors. The number of
length-three walks between each pair of roots is also bounded. -/
def H1 : Prop := ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
  ∀ (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
    2 * n ^ 2 ≤ G.edgeFinset.card → G.edgeFinset.card < 5 * n ^ 2 →
    G.edgeFinset.card ≤ 3 * n ^ 2 + 2 →
    ¬ G.Colorable 4 → (2 * G.edgeFinset.card ≤ 5 * n ^ 2 + 4 → ¬ G.Colorable 6) →
    (∀ u v : V, 2 * (n ^ 2 + 1) + ((univ : Finset (V × V)).filter
      (fun p => G.Adj u p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 v)).card ≤ G.edgeFinset.card) →
    ∃ S : Finset V, (G.edgeFinset.filter (fun e =>
      ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2

/-- In the upper range only graphs without the five-bit labeling and with
bounded length-three walk counts remain. -/
def H2 : Prop := ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
  ∀ (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
    3 * n ^ 2 + 2 < G.edgeFinset.card → G.edgeFinset.card < 5 * n ^ 2 →
    (¬ ∃ c : V → Fin 5 → Bool, ∀ x y, G.Adj x y →
      (univ.filter (fun i => c x i = c y i)).card ≤ 1) →
    (∀ u v : V, 2 * (n ^ 2 + 1) + ((univ : Finset (V × V)).filter
      (fun p => G.Adj u p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 v)).card ≤ G.edgeFinset.card) →
    ∃ S : Finset V, (G.edgeFinset.filter (fun e =>
      ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2

lemma cut_of_colorable_four {V : Type} [Fintype V] (G : SimpleGraph V) (hc : G.Colorable 4) :
    ∃ S : Finset V, 3 * (G.edgeFinset.filter (fun e =>
      ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ G.edgeFinset.card := by
  classical
  obtain ⟨c⟩ := hc
  let side (i : Fin 3) : Finset V := univ.filter fun x => c x = 0 ∨ (c x).val = i.val + 1
  let mono (i : Fin 3) (e : Sym2 V) : Prop := ∀ x ∈ e, ∀ y ∈ e, (x ∈ side i ↔ y ∈ side i)
  have table : ∀ a b : Fin 4, a ≠ b → ∑ i : Fin 3,
      (if ((a = 0 ∨ a.val = i.val + 1) ↔ (b = 0 ∨ b.val = i.val + 1)) then 1 else 0 : ℕ) = 1 := by decide
  have per_edge : ∀ e ∈ G.edgeFinset, ∑ i : Fin 3, (if mono i e then 1 else 0 : ℕ) = 1 := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      have hne := c.valid (show G.Adj x y from mem_edgeFinset.mp he)
      have pair (i : Fin 3) : mono i s(x, y) ↔
          ((c x = 0 ∨ (c x).val = i.val + 1) ↔ (c y = 0 ∨ (c y).val = i.val + 1)) := by
        simpa only [mono, side, mem_filter, mem_univ, true_and] using same_mk (side i) x y
      simp_rw [pair]
      exact table (c x) (c y) hne
  have total : ∑ i : Fin 3, (G.edgeFinset.filter (mono i)).card = G.edgeFinset.card := by
    simp only [card_filter]
    rw [sum_comm]
    simp [sum_congr rfl per_edge]
  by_contra! h
  have h0 := h (side 0)
  have h1 := h (side 1)
  have h2 := h (side 2)
  rw [Fin.sum_univ_three] at total
  dsimp only [mono] at total
  omega

lemma cut_of_five_bits {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Fin 5 → Bool)
    (hc : ∀ x y, G.Adj x y → (univ.filter (fun i => c x i = c y i)).card ≤ 1) :
    ∃ S : Finset V, 5 * (G.edgeFinset.filter (fun e =>
      ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ G.edgeFinset.card := by
  classical
  let side (i : Fin 5) : Finset V := univ.filter fun x => c x i = true
  let mono (i : Fin 5) (e : Sym2 V) : Prop := ∀ x ∈ e, ∀ y ∈ e, (x ∈ side i ↔ y ∈ side i)
  have per_edge : ∀ e ∈ G.edgeFinset, ∑ i : Fin 5, (if mono i e then 1 else 0 : ℕ) ≤ 1 := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      have pair (i : Fin 5) : mono i s(x, y) ↔ c x i = c y i := by
        change (∀ z ∈ s(x, y), ∀ w ∈ s(x, y), (z ∈ side i ↔ w ∈ side i)) ↔ _
        rw [same_mk]
        simp only [side, mem_filter, mem_univ, true_and]
        cases c x i <;> cases c y i <;> decide
      simp_rw [pair]
      simpa only [card_filter] using hc x y (mem_edgeFinset.mp he)
  have total : ∑ i : Fin 5, (G.edgeFinset.filter (mono i)).card ≤ G.edgeFinset.card := by
    simp only [card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _e ∈ G.edgeFinset, 1 := sum_le_sum per_edge
      _ = _ := by simp
  by_contra! h
  have h0 := h (side 0)
  have h1 := h (side 1)
  have h2 := h (side 2)
  have h3 := h (side 3)
  have h4 := h (side 4)
  rw [Fin.sum_univ_five] at total
  dsimp only [mono] at total
  omega

theorem cut_of_colorable_six {V : Type} [Fintype V] (G : SimpleGraph V) (hc : G.Colorable 6) :
    ∃ S : Finset V, 5 * (G.edgeFinset.filter (fun e =>
      ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 2 * G.edgeFinset.card := by
  classical
  -- Each row encodes one of the ten balanced partitions, with color zero on the marked side.
  let masks : Fin 10 → ℕ := ![7, 11, 19, 35, 13, 21, 37, 25, 41, 49]
  let bit (i : Fin 10) (a : Fin 6) := (masks i).testBit a.val
  have table : ∀ a b : Fin 6, a ≠ b →
      (∑ i : Fin 10, if bit i a = bit i b then 1 else 0 : ℕ) = 4 := by decide
  obtain ⟨c⟩ := hc
  let side (i : Fin 10) : Finset V := univ.filter fun x => bit i (c x) = true
  let mono (i : Fin 10) (e : Sym2 V) : Prop := ∀ x ∈ e, ∀ y ∈ e, (x ∈ side i ↔ y ∈ side i)
  let cost (i : Fin 10) := (G.edgeFinset.filter (mono i)).card
  have per_edge (e) (he : e ∈ G.edgeFinset) : (∑ i : Fin 10, if mono i e then 1 else 0 : ℕ) = 4 := by
    induction e using Sym2.ind with
    | h x y =>
      have pair (i : Fin 10) : mono i s(x,y) ↔ bit i (c x) = bit i (c y) := by
        change (∀ u ∈ s(x,y), ∀ v ∈ s(x,y), (u ∈ side i ↔ v ∈ side i)) ↔ _
        rw [same_mk]
        simp only [side, mem_filter, mem_univ, true_and]
        cases bit i (c x) <;> cases bit i (c y) <;> decide
      simp_rw [pair]
      exact table _ _ (c.valid (show G.Adj x y from mem_edgeFinset.mp he))
  have total : (∑ i, cost i) = G.edgeFinset.card * 4 := by
    simp only [cost, card_filter]
    rw [sum_comm, sum_congr rfl per_edge, sum_const, smul_eq_mul]
  obtain ⟨i, _, hi⟩ := univ.exists_min_image cost univ_nonempty
  have least := sum_le_sum (s := univ) (f := fun _ => cost i) hi
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at least
  refine ⟨side i, ?_⟩
  change 5 * cost i ≤ _
  omega

section
variable {V : Type} [Fintype V] [DecidableEq V]

-- The next two counting lemmas are adapted from the merged reduction
-- Erdos23.erdos_23.variants.n5.R1, lemmas toggle_count and edge_count.

lemma toggle_count (P : Finset V → Prop) [DecidablePred P] (x : V)
    (hP : ∀ T, P (symmDiff T {x}) ↔ ¬ P T) :
    2 * ((univ : Finset (Finset V)).filter P).card = 2 ^ Fintype.card V := by
  have hAB : ((univ : Finset (Finset V)).filter P).card
      = ((univ : Finset (Finset V)).filter (fun T => ¬ P T)).card := by
    apply Finset.card_nbij' (fun S => symmDiff S {x}) (fun S => symmDiff S {x})
    · intro S hS
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      rw [hP]
      exact not_not.mpr hS
    · intro S hS
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      rw [hP]
      exact hS
    · intro S _
      simp [symmDiff_symmDiff_cancel_right]
    · intro S _
      simp [symmDiff_symmDiff_cancel_right]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Finset V))) P
  rw [Finset.card_univ, Fintype.card_finset] at hsum
  omega

lemma edge_count (P : Finset V → Sym2 V → Prop)
    (hP : ∀ S u v, P S s(u, v) ↔ (u ∈ S ↔ v ∈ S))
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v x y : V) (hxy : x ≠ y)
    (hx : x ∉ G.neighborFinset u) (hx' : x ∉ G.neighborFinset v) :
    2 * ((univ : Finset (Finset V)).filter
      (fun T => P ((T ∪ G.neighborFinset u) \ G.neighborFinset v) s(x, y))).card
      = 2 ^ Fintype.card V := by
  apply toggle_count _ x
  intro T
  have hyx : y ≠ x := hxy.symm
  simp only [hP, Finset.mem_sdiff, Finset.mem_union, Finset.mem_symmDiff, Finset.mem_singleton, hyx, hx, hx',
    not_false_eq_true, and_true, or_false, true_and, false_and, and_false, false_or,
    not_true_eq_false]
  tauto

end

/-- The roots may be nonadjacent. A vertex in both neighborhoods is isolated
in their union, so either prescribed color is valid for such a vertex.
The toggle count for an outside vertex is the one in the merged n=5 reduction. -/
lemma two_roots {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ht : G.CliqueFree 3) (u v : V) :
    ∃ S : Finset V, 2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ S ↔ y ∈ S))).card + (G.edgeFinset.filter (fun e => ∀ x ∈ e,
      x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card ≤ G.edgeFinset.card := by
  let N := G.neighborFinset u ∪ G.neighborFinset v
  let side (T : Finset V) := (T ∪ G.neighborFinset u) \ G.neighborFinset v
  let mono (S : Finset V) (e : Sym2 V) := ∀ a ∈ e, ∀ b ∈ e, (a ∈ S ↔ b ∈ S)
  let inside (e : Sym2 V) := ∀ x ∈ e, x ∈ N
  have independent (p x y : V) (hxy : G.Adj x y) :
      ¬ (x ∈ G.neighborFinset p ∧ y ∈ G.neighborFinset p) := by
    rintro ⟨hx,hy⟩
    rw [mem_neighborFinset] at hx hy
    exact ht {p,x,y} (is3Clique_triple_iff.2 ⟨hx, hy, hxy⟩)
  have pointwise (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      2 * (univ.filter (fun T : Finset V => mono (side T) e)).card =
        if inside e then 0 else 2 ^ Fintype.card V := by
    split_ifs with hi
    · have zero (T : Finset V) : ¬ mono (side T) e := by
        induction e using Sym2.ind with
        | h x y =>
          have hxy : G.Adj x y := mem_edgeFinset.mp he
          have hu := independent u x y hxy
          have hv := independent v x y hxy
          have hx := hi x (Sym2.mem_mk_left x y)
          have hy := hi y (Sym2.mem_mk_right x y)
          simp only [N,mem_union] at hx hy
          simp only [mono,same_mk,side,mem_sdiff,mem_union]
          tauto
      simp [Finset.filter_false_of_mem (fun T _ => zero T)]
    · change ¬ ∀ x ∈ e, x ∈ N at hi
      push Not at hi
      obtain ⟨x,hxe,hout⟩ := hi
      have hx := Sym2.other_spec hxe
      rw [← hx] at he ⊢
      have hxy : G.Adj x (Sym2.Mem.other hxe) := mem_edgeFinset.mp he
      simp only [N,mem_union,not_or] at hout
      convert edge_count mono same_mk G u v x _ hxy.ne hout.1 hout.2 using 1
      congr 2
      ext T
      simp only [Finset.mem_filter,side]
  have avg : (∑ T : Finset V, 2 * (G.edgeFinset.filter (mono (side T))).card) =
      ∑ T : Finset V, (G.edgeFinset.filter (fun e => ¬ inside e)).card := by
    calc
      _ = ∑ e ∈ G.edgeFinset, 2 * (univ.filter (fun T : Finset V => mono (side T) e)).card := by
        simp only [card_filter,mul_sum]
        exact Finset.sum_comm
      _ = ∑ e ∈ G.edgeFinset, (if inside e then 0 else 2 ^ Fintype.card V) :=
        sum_congr rfl pointwise
      _ = _ := by
        rw [sum_ite,sum_const_zero,zero_add,sum_const,sum_const,card_univ,Fintype.card_finset]
        simp [mul_comm]
  obtain ⟨T,_,hT⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty avg.le
  have hsize := card_filter_add_card_filter_not (s := G.edgeFinset) inside
  exact ⟨side T, by change 2 * (G.edgeFinset.filter (mono (side T))).card +
    (G.edgeFinset.filter inside).card ≤ G.edgeFinset.card; omega⟩

/-- Each ordered walk r-a-b-s gives one core edge. Triangle-freeness rules
out the reverse orientation of the same middle edge. -/
lemma walk_card {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ht : G.CliqueFree 3) (r s : V) :
    ((univ : Finset (V × V)).filter (fun p => G.Adj r p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 s)).card =
    (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ G.neighborFinset r ∪ G.neighborFinset s)).card := by
  have noTri (p a b : V) (ha : G.Adj p a) (hb : G.Adj p b) (ab : G.Adj a b) : False :=
    ht {p,a,b} (is3Clique_triple_iff.2 ⟨ha,hb,ab⟩)
  apply card_bij (fun q _ => s(q.1,q.2))
  · rintro ⟨a,b⟩ h
    simp only [mem_filter,mem_univ,true_and] at h
    obtain ⟨ha,hab,hb⟩ := h
    refine mem_filter.mpr ⟨mem_edgeFinset.mpr hab, ?_⟩
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact mem_union_left _ ((mem_neighborFinset ..).2 ha)
    · exact mem_union_right _ ((mem_neighborFinset ..).2 hb.symm)
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
    simp only [mem_filter,mem_univ,true_and] at hab hcd
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (noTri r a b hab.1 hcd.1 hab.2.1).elim
  · intro e he
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨he,hN⟩ := mem_filter.mp he
      have hab : G.Adj a b := mem_edgeFinset.mp he
      have ha := hN a (Sym2.mem_mk_left a b)
      have hb := hN b (Sym2.mem_mk_right a b)
      simp only [mem_union,mem_neighborFinset] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact (noTri r a b ha hb hab).elim
      · exact ⟨(a,b), by simp [ha,hab,hb.symm], rfl⟩
      · exact ⟨(b,a), by simp [hb,hab.symm,ha.symm], Sym2.eq_swap⟩
      · exact (noTri s a b ha hb hab).elim

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R2.H1 := by
  intro low high n V _ hV G htri hmax hmin hmaxEdges
  classical
  by_cases core : ∀ u v : V, 2 * (n ^ 2 + 1) + ((univ : Finset (V × V)).filter
      (fun p => G.Adj u p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 v)).card ≤ G.edgeFinset.card
  swap
  · push Not at core
    obtain ⟨u, v, large⟩ := core
    rw [walk_card G htri u v] at large
    obtain ⟨S, hS⟩ := two_roots G htri u v
    exact ⟨S, by omega⟩
  by_cases hb : ∃ c : V → Fin 5 → Bool, ∀ x y, G.Adj x y →
      (univ.filter (fun i => c x i = c y i)).card ≤ 1
  · obtain ⟨c, hc⟩ := hb
    obtain ⟨S, hS⟩ := cut_of_five_bits G c hc
    exact ⟨S, by omega⟩
  by_cases hm : G.edgeFinset.card ≤ 3 * n ^ 2 + 2
  · by_cases four : G.Colorable 4
    · obtain ⟨S, hS⟩ := cut_of_colorable_four G four
      exact ⟨S, by omega⟩
    by_cases six : 2 * G.edgeFinset.card ≤ 5 * n ^ 2 + 4 → ¬ G.Colorable 6
    · exact low n V hV G htri hmax hmin hmaxEdges hm four six core
    push Not at six
    obtain ⟨small, hc⟩ := six
    obtain ⟨S, hS⟩ := cut_of_colorable_six G hc
    exact ⟨S, by omega⟩
  exact high n V hV G htri hmax (by omega) hmaxEdges hb core

end OMA.R_Erdos23_erdos_23_R2_H1_R2
