import X02
import MotzkinStraus

open Finset

namespace X02
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A clique in the complement on the open neighbourhood lifts to independent
neighbours in the original graph. Its size is also bounded by the degree. -/
theorem neighbourhood_complement_clique_bound {r : ℕ} (hs : InducedStarFree G r) (v : V) :
    (Gᶜ.induce (G.neighborFinset v : Set V)).cliqueNum ≤ min (G.degree v) (r - 1) := by
  classical
  obtain ⟨q, hq⟩ := (Gᶜ.induce (G.neighborFinset v : Set V)).exists_isNClique_cliqueNum
  rw [SimpleGraph.isNClique_induce_iff] at hq
  have sub : q.map (.subtype (· ∈ G.neighborFinset v)) ⊆ G.neighborFinset v := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  have hstar := hs v _ sub (fun x hx y hy hxy =>
    ((G.compl_adj x y).mp (hq.isClique hx hy hxy)).2)
  have hd := Finset.card_le_card sub
  have size_eq : q.card = (Gᶜ.induce (G.neighborFinset v : Set V)).cliqueNum := by
    simpa only [Finset.card_map] using hq.card_eq
  simp only [Finset.card_map] at hd hstar
  rw [size_eq] at hd hstar
  exact le_min (by simpa only [G.card_neighborFinset_eq_degree] using hd) (by omega)

/-- Twice the contribution of an unordered missing pair is obtained by adding
its two orientations. Equal vertices contribute zero. -/
def missingEntry (w : V → ℝ) (x y : V) : ℝ :=
  if x ≠ y ∧ ¬ G.Adj x y then w x * w y else 0

/-- Manuscript local estimate. The numerator is an ambient-vertex sum over
distinct nonadjacent neighbours. The degree assumption is local to v. -/
theorem neighbourhood_missing_pair_bound {r : ℕ} (hr : 2 ≤ r)
    (hs : InducedStarFree G r) (v : V) (hd : 0 < G.degree v)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ x ∈ G.neighborFinset v, ∑ y ∈ G.neighborFinset v, missingEntry G w x y) / 2 ≤
      (((min (G.degree v) (r-1) : ℕ) : ℝ) - 1) /
        (2 * ((min (G.degree v) (r-1) : ℕ) : ℝ)) * (∑ x ∈ G.neighborFinset v, w x)^2 := by
  classical
  let s := G.neighborFinset v
  let J := Gᶜ.induce (s : Set V)
  let m := min (G.degree v) (r-1)
  have hm : 1 ≤ m := le_min hd (by omega)
  have hcap : J.cliqueNum ≤ m := neighbourhood_complement_clique_bound G hs v
  have convertSum (f : V → ℝ) :
      (∑ x : ↥(s : Set V), f x.val) = ∑ x ∈ s, f x :=
    (Finset.sum_subtype s (fun _ => Iff.rfl) f).symm
  have hentry (x y : ↥(s : Set V)) :
      MotzkinStraus.entry J (fun z => w z.val) x y = missingEntry G w x.val y.val := by
    have adj : J.Adj x y ↔ x.val ≠ y.val ∧ ¬ G.Adj x.val y.val :=
      G.compl_adj x.val y.val
    by_cases e : J.Adj x y
    · simp [MotzkinStraus.entry, missingEntry, e, adj.mp e]
    · have hn := mt adj.mpr e
      simp only [MotzkinStraus.entry, missingEntry, if_neg e, if_neg hn]
  have henergy : MotzkinStraus.ordered J Finset.univ (fun z => w z.val) =
      ∑ x ∈ s, ∑ y ∈ s, missingEntry G w x y := by
    unfold MotzkinStraus.ordered
    simp_rw [hentry]
    calc
      _ = ∑ x : ↥(s : Set V), ∑ y ∈ s, missingEntry G w x.val y := by
        apply Finset.sum_congr rfl
        intro x _
        exact convertSum (missingEntry G w x.val)
      _ = _ := convertSum (fun x => ∑ y ∈ s, missingEntry G w x y)
  have bound := MotzkinStraus.weighted_motzkin_straus J m hm hcap
    (fun z => w z.val) (fun z => hw z.val)
  rw [henergy, convertSum w] at bound
  exact bound

#print axioms neighbourhood_complement_clique_bound
#print axioms neighbourhood_missing_pair_bound
end X02
