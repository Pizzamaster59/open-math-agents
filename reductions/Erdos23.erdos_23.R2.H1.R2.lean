import OMAReductions.R_Erdos23_erdos_23_R2

/-!
Two cut bounds for the middle-density range in Erdős problem 23.

Three balanced partitions of a four-color palette count each edge once. Thus a
four-colorable graph with at most 3n² + 2 edges has a cut deleting at most n².
For the entire middle band, consider graphs mapping to the finite graph on
five-bit words in which adjacent words differ in at least four coordinates.
The five coordinate cuts count each edge at most once. This covers, for example,
graphs mapping to the Clebsch graph on the even-weight words at distance four.
-/

namespace OMA.R_Erdos23_erdos_23_R2_H1_R2

open SimpleGraph Finset
open OMA.R_Erdos23_erdos_23_R2 (same_mk)
open scoped Classical

/-- In the lower band it suffices to consider chromatic number at least five
and graphs with no five-bit labeling of the indicated kind. -/
def H1 : Prop := ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
  ∀ (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
    2 * n ^ 2 ≤ G.edgeFinset.card → G.edgeFinset.card < 5 * n ^ 2 →
    G.edgeFinset.card ≤ 3 * n ^ 2 + 2 → ¬ G.Colorable 4 →
    (¬ ∃ c : V → Fin 5 → Bool, ∀ x y, G.Adj x y →
      (univ.filter (fun i => c x i = c y i)).card ≤ 1) →
    ∃ S : Finset V, (G.edgeFinset.filter (fun e =>
      ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2

/-- In the upper band the five-coordinate cut certificate alone suffices to
exclude every graph with such a labeling, independently of chromatic number. -/
def H2 : Prop := ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
  ∀ (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
    3 * n ^ 2 + 2 < G.edgeFinset.card → G.edgeFinset.card < 5 * n ^ 2 →
    (¬ ∃ c : V → Fin 5 → Bool, ∀ x y, G.Adj x y →
      (univ.filter (fun i => c x i = c y i)).card ≤ 1) →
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

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R2.H1 := by
  intro low high n V _ hV G htri hmax hmin hmaxEdges
  classical
  by_cases hb : ∃ c : V → Fin 5 → Bool, ∀ x y, G.Adj x y →
      (univ.filter (fun i => c x i = c y i)).card ≤ 1
  · obtain ⟨c, hc⟩ := hb
    obtain ⟨S, hS⟩ := cut_of_five_bits G c hc
    exact ⟨S, by omega⟩
  by_cases hm : G.edgeFinset.card ≤ 3 * n ^ 2 + 2
  · by_cases hfour : G.Colorable 4
    · obtain ⟨S, hS⟩ := cut_of_colorable_four G hfour
      exact ⟨S, by omega⟩
    exact low n V hV G htri hmax hmin hmaxEdges hm hfour hb
  exact high n V hV G htri hmax (by omega) hmaxEdges hb

end OMA.R_Erdos23_erdos_23_R2_H1_R2
