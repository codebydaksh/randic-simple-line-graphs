import GlobalBound
import EndpointCascade

open Finset Filter Topology
namespace X02.EndpointSteps
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Any subset of the closed support neighbourhood avoiding its specified
leaf is a clique. In particular the statement applies after all leaves are removed. -/
theorem support_edge_identity (hs : InducedStarFree G 3)
    {s l : V} (hsl : G.Adj s l) (hl : G.degree l = 1)
    (t : Finset V) (ht : t ⊆ closed G s) (havoid : l ∉ t) (w : V → ℝ) :
    MotzkinStraus.ordered G t w / 2 =
      ((∑ x ∈ t, w x)^2 - ∑ x ∈ t, (w x)^2)/2 := by
  classical
  have clique : G.IsClique (t : Set V) := by
    intro x hx y hy hxy
    have cx := ht hx
    have cy := ht hy
    simp only [closed, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at cx cy
    rcases cx with ex | ax
    · subst x
      exact cy.resolve_left (Ne.symm hxy)
    · rcases cy with ey | ay
      · subst y
        exact ax.symm
      · exact support_neighbours_adj G hs hsl hl ax ay
          (fun e => havoid (e ▸ hx)) (fun e => havoid (e ▸ hy)) hxy
  have noMissing : (∑ x ∈ t, ∑ y ∈ t, missingEntry G w x y) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    by_cases h : x = y
    · subst y
      simp [missingEntry]
    · simp [missingEntry, clique hx hy h]
  have partition := weighted_pair_partition G t w
  rw [noMissing, add_zero] at partition
  linarith only [partition]

/-- For minimum degree two the original cap already works at r = 3. -/
private theorem endpoint_degree (d : ℕ) (hd : 2 ≤ d) :
    2/(3:ℝ)^2 ≤ contribution 3 ((d:ℝ)+1) (min (d:ℝ) (3-1))
      (min (1/((d:ℝ)+1)) (2/3)) := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  let b : ℝ := (d:ℝ)+1
  have hb : 3 ≤ b := by dsimp [b]; linarith
  have pos : 0 < b := by linarith
  have cap : 1/b ≤ 2/3 := (div_le_div_iff₀ pos (by norm_num : (0:ℝ)<3)).2 (by linarith)
  change 2/(3:ℝ)^2 ≤ contribution 3 b (min (d:ℝ) (3-1)) (min (1/b) (2/3))
  rw [min_eq_right (show (3:ℝ)-1 ≤ d by linarith), min_eq_left cap]
  have formula : contribution 3 b (3-1) (1/b) =
      2/(3:ℝ)^2 + (b-3)/(6*b^2) := by
    unfold contribution
    field_simp <;> ring
  rw [formula]
  exact le_add_of_nonneg_right (div_nonneg (by linarith) (by positivity))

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
private theorem endpoint_sum (r : ℕ) (hr : r = 3) (hmin : ∀ v, 2 ≤ G.degree v)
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
    have c : 2/(r : ℝ)^2 ≤ contribution r ((G.degree v : ℝ)+1)
        (min (G.degree v : ℝ) ((r : ℝ)-1)) (cappedWeight G r v) := by
      subst r
      simpa only [cappedWeight, Nat.cast_ofNat] using endpoint_degree (G.degree v) (hmin v)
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

theorem claw_free_min_degree_two [Nonempty V] (hs : InducedStarFree G 3)
    (hd : ∀ v, 2 ≤ G.degree v) :
    2*(Fintype.card V : ℝ)/9 < modRandic G := by
  have pos (v : V) : 0 < G.degree v := lt_of_lt_of_le (by decide : 0 < 2) (hd v)
  have h := endpoint_sum G 3 rfl hd pos hs
  rw [sum_closedEdgeWeight_eq_charge G] at h
  have res := h.trans_lt (strict_total_charge G 3 pos)
  norm_num at res ⊢
  exact res

/-- Two affine blocks meeting in rows i < j of a bundle have the same
slope and intercept, even over a prime-power residue ring. -/
theorem affine_block_identification {P a k : ℕ} (hp : P.Prime)
    (ha : 0 < a) (hk : k ≤ P) (i j : Fin k) (hij : i.val < j.val)
    (b c b' c' : ZMod (P^a))
    (hi : b+c*(i.val : ZMod (P^a)) = b'+c'*(i.val : ZMod (P^a)))
    (hj : b+c*(j.val : ZMod (P^a)) = b'+c'*(j.val : ZMod (P^a))) :
    b = b' ∧ c = c' := by
  have hpos : 0 < j.val-i.val := by omega
  have hjk := j.isLt
  have hlt : j.val-i.val < P := by omega
  have unit := (ZMod.isUnit_natCast_iff_not_dvd_pow hp ha (a := j.val-i.val)).mpr
    (fun d => (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hpos d))
  have castSub : ((j.val-i.val : ℕ) : ZMod (P^a)) = (j.val : ZMod (P^a)) - i.val :=
    Nat.cast_sub (Nat.le_of_lt hij)
  have slopes : c = c' := by
    apply unit.mul_right_cancel
    rw [castSub]
    linear_combination hj - hi
  exact ⟨by simpa [slopes] using hi, slopes⟩

/-- Select a depth and then a prime. The premise isolates the still-open task
of realizing the fixed-depth ratio limit for the concrete graph family. -/
theorem two_stage_witness (r : ℝ) (hr : 3 ≤ r)
    (ratio : ℕ → {p : ℕ // Nat.Prime p} → ℝ)
    (fixedDepth : ∀ L, 1 ≤ L → Tendsto (ratio L) atTop
      (𝓝 (2/r^2+(r-2)^2/(2*r^2*(r*2^L-1))))) {ε : ℝ} (he : 0 < ε) :
    ∃ L, 1 ≤ L ∧ ∃ p, ratio L p < 2/r^2+ε := by
  letI : Nonempty {p : ℕ // Nat.Prime p} := ⟨⟨2, Nat.prime_two⟩⟩
  have depth := (tendsto_order.mp (cascade_depth_limit r hr)).2
    (2/r^2+ε) (by linarith)
  obtain ⟨L,hL,small⟩ := ((eventually_ge_atTop (1:ℕ)).and depth).exists
  have primes := (tendsto_order.mp (fixedDepth L hL)).2 (2/r^2+ε) small
  exact ⟨L,hL,primes.exists⟩

#print axioms support_edge_identity
#print axioms claw_free_min_degree_two
#print axioms affine_block_identification
#print axioms two_stage_witness
end X02.EndpointSteps