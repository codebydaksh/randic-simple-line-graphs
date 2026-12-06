import ClosedEdge

open Finset
namespace X02
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma extend_sum (s : Finset V) (f : V → ℝ) :
    (∑ x ∈ s, f x) = ∑ x : V, if x ∈ s then f x else 0 := by
  rw [← Finset.sum_filter]
  simp

/-- Count ordered pairs by their two endpoints, then by their common centres. -/
theorem closed_pair_double_count (f : V → V → ℝ) :
    (∑ v : V, ∑ x ∈ closed G v, ∑ y ∈ closed G v, f x y) =
    ∑ x : V, ∑ y : V, ((closed G x ∩ closed G y).card : ℝ) * f x y := by
  classical
  let term (v x y : V) : ℝ := if v ∈ closed G x ∩ closed G y then f x y else 0
  have atCentre (v : V) :
      (∑ x ∈ closed G v, ∑ y ∈ closed G v, f x y) =
      ∑ x : V, ∑ y : V, term v x y := by
    rw [extend_sum (closed G v) (fun x => ∑ y ∈ closed G v, f x y)]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ closed G v
    · rw [if_pos hx, extend_sum (closed G v) (f x)]
      apply Finset.sum_congr rfl
      intro y _
      have hx' := (mem_closed_comm G v x).mp hx
      by_cases hy : y ∈ closed G v
      · have hy' := (mem_closed_comm G v y).mp hy
        simp [term, hx', hy', hy]
      · have hy' := mt (mem_closed_comm G v y).mpr hy
        simp [term, hx', hy', hy]
    · have hx' := mt (mem_closed_comm G v x).mpr hx
      simp [term, hx, hx']
  have atPair (x y : V) : (∑ v : V, term v x y) =
      ((closed G x ∩ closed G y).card : ℝ) * f x y := by
    change (∑ v : V, if v ∈ closed G x ∩ closed G y then f x y else 0) = _
    rw [← extend_sum (closed G x ∩ closed G y) (fun _ => f x y)]
    simp [nsmul_eq_mul]
  simp_rw [atCentre]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun y _ => atPair x y)

/-- Each unordered edge is charged once for every closed neighbourhood containing it. -/
theorem sum_closedEdgeWeight_eq_charge (w : V → ℝ) :
    (∑ v : V, closedEdgeWeight G v w) =
    (∑ x : V, ∑ y ∈ G.neighborFinset x,
      ((closed G x ∩ closed G y).card : ℝ) * w x * w y) / 2 := by
  classical
  simp only [closedEdgeWeight, MotzkinStraus.ordered, div_eq_mul_inv, ← Finset.sum_mul]
  rw [closed_pair_double_count G (MotzkinStraus.entry G w)]
  apply congrArg (fun z : ℝ => z * (2 : ℝ)⁻¹)
  apply Finset.sum_congr rfl
  intro x _
  rw [extend_sum (G.neighborFinset x)]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : G.Adj x y <;> simp [MotzkinStraus.entry, G.mem_neighborFinset, h, mul_assoc]

/-- The tangent bound with the terms grouped for the two neighbourhood double counts. -/
private lemma linear_local (R m p D a E : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hE : (p+(m-1)*a)^2/(2*m) - (m-1)*a^2/2 - D/2 ≤ E) :
    (2/R)*p - D/2 + ((2/R)*(m-1)*a - 2*m/R^2 - (m-1)*a^2/2) ≤ E := by
  let u := p+(m-1)*a
  have tangent := square_tangent u m (2/R) hm
  have rem_nonneg : 0 ≤ (u-m*(2/R))^2/(2*m) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have intercept : m*(2/R)^2/2 = 2*m/R^2 := by
    field_simp <;> ring
  rw [intercept] at tangent
  change u^2/(2*m) - (m-1)*a^2/2 - D/2 ≤ E at hE
  have lower : (2/R)*u - 2*m/R^2 - (m-1)*a^2/2 - D/2 ≤ E := by
    linarith only [hE, tangent, rem_nonneg]
  calc
    _ = (2/R)*u - 2*m/R^2 - (m-1)*a^2/2 - D/2 := by dsimp only [u]; ring
    _ ≤ E := lower

/-- Sum the local lower bounds with the capped weights used in the paper. -/
theorem sum_closedEdgeWeight_lower (r : ℕ) (hr : 4 ≤ r)
    (hd : ∀ v, 0 < G.degree v) (hs : InducedStarFree G r) :
    2*(Fintype.card V : ℝ)/(r : ℝ)^2 ≤ ∑ v : V, closedEdgeWeight G v (cappedWeight G r) := by
  classical
  let w := cappedWeight G r
  let b (v : V) : ℝ := (G.degree v : ℝ)+1
  let m (v : V) : ℝ := (min (G.degree v) (r-1) : ℕ)
  let p (v : V) := ∑ x ∈ closed G v, w x
  let D (v : V) := ∑ x ∈ closed G v, (w x)^2
  let t : ℝ := 2/(r : ℝ)
  let k (v : V) := t*(m v-1)*w v - 2*m v/(r : ℝ)^2 - (m v-1)*(w v)^2/2
  have hw (v : V) : 0 ≤ w v := by
    change 0 ≤ min _ _
    exact le_min (by positivity) (by positivity)
  have hp : (∑ v : V, p v) = ∑ v : V, b v * w v := closed_double_count G w
  have hD : (∑ v : V, D v) = ∑ v : V, b v * (w v)^2 :=
    closed_double_count G (fun x => (w x)^2)
  have localBound (v : V) : t*p v - D v/2 + k v ≤ closedEdgeWeight G v w := by
    have hn : 1 ≤ min (G.degree v) (r-1) := le_min (hd v) (by omega)
    have hm : 0 < m v := by
      change (0 : ℝ) < ((min (G.degree v) (r-1) : ℕ) : ℝ)
      exact Nat.cast_pos.mpr (show 0 < min (G.degree v) (r-1) from hn)
    exact linear_local (r : ℝ) (m v) (p v) (D v) (w v) _
      (by exact_mod_cast (show 0 < r by omega)) hm
      (closed_edge_square_bound G (by omega : 2 ≤ r) hs v (hd v) w hw)
  have single (v : V) : 2/(r : ℝ)^2 ≤ t*(b v*w v) - (b v*(w v)^2)/2 + k v := by
    have hm : m v = min (G.degree v : ℝ) ((r : ℝ)-1) := by
      simp [m, Nat.cast_min, Nat.cast_sub (by omega : 1 ≤ r)]
    have c := degree_contribution r (G.degree v) hr (hd v)
    change 2/(r : ℝ)^2 ≤ contribution r (b v) (min (G.degree v : ℝ) ((r : ℝ)-1)) (w v) at c
    rw [← hm] at c
    refine c.trans_eq ?_
    dsimp only [contribution, k, t]
    ring
  calc
    2*(Fintype.card V : ℝ)/(r : ℝ)^2 = ∑ _v : V, 2/(r : ℝ)^2 := by
      simp [nsmul_eq_mul]
      <;> ring
    _ ≤ ∑ v : V, (t*(b v*w v) - (b v*(w v)^2)/2 + k v) :=
      Finset.sum_le_sum (fun v _ => single v)
    _ = ∑ v : V, (t*p v - D v/2 + k v) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, div_eq_mul_inv,
        ← Finset.mul_sum, ← Finset.sum_mul, hp, hD]
    _ ≤ ∑ v : V, closedEdgeWeight G v w := Finset.sum_le_sum (fun v _ => localBound v)

/-- The strict X02 graph lower bound for every r ≥ 4. -/
theorem global_capped_lower_bound [Nonempty V] (r : ℕ) (hr : 4 ≤ r)
    (hd : ∀ v, 0 < G.degree v) (hs : InducedStarFree G r) :
    2*(Fintype.card V : ℝ)/(r : ℝ)^2 < modRandic G := by
  have h := sum_closedEdgeWeight_lower G r hr hd hs
  rw [sum_closedEdgeWeight_eq_charge G] at h
  exact h.trans_lt (strict_total_charge G r hd)

/-- Discharge the proposition stored in the original X02 module. -/
theorem lowerBoundGoal_proved (r : ℕ) : LowerBoundGoal G r := by
  intro hr hV hd hs
  letI : Nonempty V := hV
  exact global_capped_lower_bound G r hr hd hs

#print axioms global_capped_lower_bound
#print axioms lowerBoundGoal_proved
end X02
