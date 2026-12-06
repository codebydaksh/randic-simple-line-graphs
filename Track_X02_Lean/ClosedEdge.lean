import Neighbourhood

open Finset
namespace X02

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The sum of edge products in the induced closed neighbourhood, with each
unordered edge counted once. -/
noncomputable def closedEdgeWeight (v : V) (w : V → ℝ) : ℝ :=
  MotzkinStraus.ordered G (closed G v) w / 2

private lemma pair_partition (w : V → ℝ) (x y : V) :
    MotzkinStraus.entry G w x y + missingEntry G w x y +
      (if y = x then w x ^ 2 else 0) = w x * w y := by
  by_cases he : y = x
  · subst y
    simp [MotzkinStraus.entry, missingEntry, pow_two]
  · by_cases ha : G.Adj x y <;>
      simp [MotzkinStraus.entry, missingEntry, he, Ne.symm he, ha]

/-- Partition ordered pairs into edges, distinct missing pairs and the diagonal. -/
theorem weighted_pair_partition (s : Finset V) (w : V → ℝ) :
    MotzkinStraus.ordered G s w +
      (∑ x ∈ s, ∑ y ∈ s, missingEntry G w x y) +
      (∑ x ∈ s, w x ^ 2) = (∑ x ∈ s, w x)^2 := by
  have row (x : V) (hx : x ∈ s) :
      (∑ y ∈ s, MotzkinStraus.entry G w x y) +
      (∑ y ∈ s, missingEntry G w x y) + w x^2 = w x * (∑ y ∈ s, w y) := by
    calc
      _ = ∑ y ∈ s, (MotzkinStraus.entry G w x y + missingEntry G w x y +
          (if y = x then w x^2 else 0)) := by
            simp [Finset.sum_add_distrib, hx]
      _ = ∑ y ∈ s, w x * w y := Finset.sum_congr rfl (fun y _ => pair_partition G w x y)
      _ = _ := (Finset.mul_sum ..).symm
  unfold MotzkinStraus.ordered
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl row,
      ← Finset.sum_mul]
  ring

theorem closed_missing_eq_open (v : V) (w : V → ℝ) :
    (∑ x ∈ closed G v, ∑ y ∈ closed G v, missingEntry G w x y) =
      ∑ x ∈ G.neighborFinset v, ∑ y ∈ G.neighborFinset v, missingEntry G w x y := by
  have hv : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
  have first : (∑ y ∈ G.neighborFinset v, missingEntry G w v y) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    simp [missingEntry, (G.mem_neighborFinset v y).mp hy]
  have last : (∑ x ∈ G.neighborFinset v, missingEntry G w x v) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp [missingEntry, ((G.mem_neighborFinset v x).mp hx).symm]
  have diag : missingEntry G w v v = 0 := by simp [missingEntry]
  simp only [closed, Finset.sum_insert hv, Finset.sum_add_distrib, first, last, diag, zero_add]

/-- Local estimate from Sections 2–3: subtract the open-neighbourhood missing
pair bound from the total distinct-pair mass in the closed neighbourhood. -/
theorem closed_edge_subtraction {r : ℕ} (hr : 2 ≤ r) (hs : InducedStarFree G r)
    (v : V) (hd : 0 < G.degree v) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    let m : ℝ := (min (G.degree v) (r-1) : ℕ)
    let p := ∑ x ∈ closed G v, w x
    let D := ∑ x ∈ closed G v, w x^2
    (p^2-D)/2 - (m-1)/(2*m)*(p-w v)^2 ≤ closedEdgeWeight G v w := by
  dsimp only
  have mass : (∑ x ∈ closed G v, w x) - w v = ∑ x ∈ G.neighborFinset v, w x := by
    rw [closed, Finset.sum_insert (G.notMem_neighborFinset_self v)]
    ring
  have partition := weighted_pair_partition G (closed G v) w
  rw [closed_missing_eq_open G v w] at partition
  have miss := neighbourhood_missing_pair_bound G hr hs v hd w hw
  rw [← mass] at miss
  unfold closedEdgeWeight
  linarith only [partition, miss]

/-- Completed-square form for summing the local estimates in the global proof. -/
theorem closed_edge_square_bound {r : ℕ} (hr : 2 ≤ r) (hs : InducedStarFree G r)
    (v : V) (hd : 0 < G.degree v) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    let m : ℝ := (min (G.degree v) (r-1) : ℕ)
    let p := ∑ x ∈ closed G v, w x
    let D := ∑ x ∈ closed G v, w x^2
    (p+(m-1)*w v)^2/(2*m) - (m-1)*(w v)^2/2 - D/2 ≤ closedEdgeWeight G v w := by
  have identity (m p D a : ℝ) (hm : m ≠ 0) :
      (p+(m-1)*a)^2/(2*m) - (m-1)*a^2/2 - D/2 =
      (p^2-D)/2 - (m-1)/(2*m)*(p-a)^2 := by
    field_simp [hm] <;> ring
  have hn : 1 ≤ min (G.degree v) (r-1) := le_min hd (by omega)
  have hp : (0 : ℝ) < ((min (G.degree v) (r-1) : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < min (G.degree v) (r-1) from hn)
  dsimp only
  rw [identity _ _ _ _ (ne_of_gt hp)]
  exact closed_edge_subtraction G hr hs v hd w hw

#print axioms closed_edge_square_bound
end X02
