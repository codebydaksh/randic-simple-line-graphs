import Mathlib

open Finset
namespace X02
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- All pairwise nonadjacent subsets of each open neighbourhood have size < r. -/
def InducedStarFree (r : ℕ) : Prop :=
  ∀ v (s : Finset V), s ⊆ G.neighborFinset v →
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ G.Adj x y) → s.card < r

def closed (v : V) : Finset V := insert v (G.neighborFinset v)

theorem mem_closed_comm (v x : V) : x ∈ closed G v ↔ v ∈ closed G x := by
  simp only [closed, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
  constructor <;> rintro (h | h)
  · exact Or.inl h.symm
  · exact Or.inr h.symm
  · exact Or.inl h.symm
  · exact Or.inr h.symm

theorem card_closed (v : V) : (closed G v).card = G.degree v + 1 := by
  rw [closed, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree]

/-- Applying this with w and with fun x => (w x)^2 gives both double counts. -/
theorem closed_double_count (w : V → ℝ) :
    (∑ v : V, ∑ x ∈ closed G v, w x) =
      ∑ x : V, ((G.degree x : ℝ) + 1) * w x := by
  classical
  have expand (v : V) : (∑ x ∈ closed G v, w x) =
      ∑ x : V, if x ∈ closed G v then w x else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [mem_closed_comm G _ x]
  rw [← Finset.sum_filter]
  simp [card_closed, nsmul_eq_mul]

def modRandic : ℝ :=
  (∑ x : V, ∑ y ∈ G.neighborFinset x,
    (1 : ℝ) / (max (G.degree x) (G.degree y) : ℕ)) / 2

def cappedWeight (r : ℕ) (v : V) : ℝ :=
  min (1 / ((G.degree v : ℝ) + 1)) (2 / (r : ℝ))

theorem charge_per_pair (x y : V) (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hu : ∀ v, w v ≤ 1 / ((G.degree v : ℝ) + 1))
    (hx : 0 < G.degree x) (hy : 0 < G.degree y) :
    ((closed G x ∩ closed G y).card : ℝ) * w x * w y <
      1 / max (G.degree x : ℝ) (G.degree y : ℝ) := by
  have bound (a b : V) :
      ((closed G a ∩ closed G b).card : ℝ) ≤ (G.degree a : ℝ) + 1 := by
    have hn : (closed G a ∩ closed G b).card ≤ G.degree a + 1 := by
      rw [← card_closed G a]
      exact Finset.card_le_card Finset.inter_subset_left
    exact_mod_cast hn
  have unit (a b : V) :
      ((closed G a ∩ closed G b).card : ℝ) * w a ≤ 1 := by
    calc
      _ ≤ ((G.degree a : ℝ) + 1) * (1 / ((G.degree a : ℝ) + 1)) :=
        mul_le_mul (bound a b) (hu a) (hw a) (by positivity)
      _ = 1 := by field_simp
  have dir (a b : V) (hb : 0 < G.degree b) :
      ((closed G a ∩ closed G b).card : ℝ) * w a * w b < 1 / (G.degree b : ℝ) := by
    have hb' : 0 < (G.degree b : ℝ) := by exact_mod_cast hb
    calc
      _ ≤ 1 * w b := mul_le_mul_of_nonneg_right (unit a b) (hw b)
      _ ≤ 1 / ((G.degree b : ℝ) + 1) := by simpa using hu b
      _ < 1 / (G.degree b : ℝ) := one_div_lt_one_div_of_lt hb' (by linarith)
  rcases le_total (G.degree x : ℝ) (G.degree y : ℝ) with h | h
  · rw [max_eq_right h]
    exact dir x y hy
  · rw [max_eq_left h]
    simpa [Finset.inter_comm, mul_assoc, mul_left_comm, mul_comm] using dir y x hx

theorem square_tangent (u m t : ℝ) (hm : 0 < m) :
    u^2/(2*m) = t*u - m*t^2/2 + (u-m*t)^2/(2*m) := by
  field_simp
  <;> ring

def contribution (r b m w : ℝ) : ℝ :=
  (2/r)*(b+m-1)*w - 2*m/r^2 - (b+m-1)*w^2/2

theorem capped_case (r d : ℝ) (hr : 0 < r) (hd : 1 ≤ d) :
    2/r^2 ≤ contribution r (d+1) d (2/r) := by
  have e : contribution r (d+1) d (2/r) = 2*d/r^2 := by
    unfold contribution
    field_simp
    <;> ring
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem middle_case (r d : ℝ) (hr : 0 < r) (hd : 2 ≤ d)
    (hlo : d+1 ≤ r) (hhi : r ≤ 2*(d+1)) :
    2/r^2 ≤ contribution r (d+1) d (1/(d+1)) := by
  have hb : 0 < d+1 := by linarith
  let x := r/(d+1)
  have hx : 1 ≤ x := (le_div_iff₀ hb).2 (by linarith)
  have hy : x ≤ 2 := (div_le_iff₀ hb).2 hhi
  have hsq : 1 ≤ 2-(x-2)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 3-x by linarith)]
  have e : contribution r (d+1) d (1/(d+1)) = d*(2-(x-2)^2)/r^2 := by
    dsimp [contribution,x]
    field_simp
    <;> ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith [mul_nonneg (show 0 ≤ d by linarith) (sub_nonneg.mpr hsq)]

theorem high_case (r b : ℝ) (hr : 4 ≤ r) (hb : r < b) :
    2/r^2 ≤ contribution r b (r-1) (1/b) := by
  have rp : 0 < r := by linarith
  have bp : 0 < b := by linarith
  have h : 0 ≤ (3*r-8)*b-(r-2)*r := by
    nlinarith [mul_nonneg (show 0 ≤ 3*r-8 by linarith) (sub_nonneg.mpr hb.le),
      mul_nonneg rp.le (show 0 ≤ r-3 by linarith)]
  have e : contribution r b (r-1) (1/b) =
      2/r^2 + ((3*r-8)*b-(r-2)*r)/(2*r*b^2) := by
    unfold contribution
    field_simp
    <;> ring
  rw [e]
  exact le_add_of_nonneg_right (div_nonneg h (by positivity))

theorem degree_contribution (r d : ℕ) (hr : 4 ≤ r) (hd : 1 ≤ d) :
    2 / (r : ℝ)^2 ≤ contribution r ((d : ℝ)+1)
      (min (d : ℝ) ((r : ℝ)-1)) (min (1/((d : ℝ)+1)) (2/(r : ℝ))) := by
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have rp : 0 < (r : ℝ) := by linarith
  have bp : 0 < (d : ℝ)+1 := by linarith
  by_cases h₁ : 2*(d+1) ≤ r
  · have h : 2*((d : ℝ)+1) ≤ r := by exact_mod_cast h₁
    have hw : (2 : ℝ)/r ≤ 1/((d : ℝ)+1) := (div_le_div_iff₀ rp bp).2 (by linarith)
    rw [min_eq_left (show (d : ℝ) ≤ r-1 by linarith), min_eq_right hw]
    exact capped_case _ _ rp hd'
  · by_cases h₂ : d+1 ≤ r
    · have h : (d : ℝ)+1 ≤ r := by exact_mod_cast h₂
      have hn : r ≤ 2*(d+1) := by omega
      have hi : (r : ℝ) ≤ 2*((d : ℝ)+1) := by exact_mod_cast hn
      have hd₂ : 2 ≤ d := by omega
      have hw : 1/((d : ℝ)+1) ≤ 2/(r : ℝ) := (div_le_div_iff₀ bp rp).2 (by linarith)
      rw [min_eq_left (show (d : ℝ) ≤ r-1 by linarith), min_eq_left hw]
      exact middle_case _ _ rp (by exact_mod_cast hd₂) h hi
    · have hh : r < d+1 := Nat.lt_of_not_ge h₂
      have h : (r : ℝ) < (d : ℝ)+1 := by exact_mod_cast hh
      have hw : 1/((d : ℝ)+1) ≤ 2/(r : ℝ) := (div_le_div_iff₀ bp rp).2 (by linarith)
      rw [min_eq_right (show (r : ℝ)-1 ≤ d by linarith), min_eq_left hw]
      exact high_case _ _ hr' h

theorem strict_total_charge [Nonempty V] (r : ℕ) (hd : ∀ v, 0 < G.degree v) :
    (∑ x : V, ∑ y ∈ G.neighborFinset x,
      ((closed G x ∩ closed G y).card : ℝ) * cappedWeight G r x * cappedWeight G r y) / 2
      < modRandic G := by
  classical
  unfold modRandic
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro x _
  have hn : (G.neighborFinset x).Nonempty := Finset.card_pos.mp (by
    rw [G.card_neighborFinset_eq_degree]
    exact hd x)
  apply Finset.sum_lt_sum_of_nonempty hn
  intro y _
  have hw (v : V) : 0 ≤ cappedWeight G r v := by
    unfold cappedWeight
    exact le_min (by positivity) (by positivity)
  simpa only [Nat.cast_max] using charge_per_pair G x y (cappedWeight G r) hw
    (fun v => min_le_left _ _) (hd x) (hd y)

#print axioms degree_contribution
#print axioms strict_total_charge

/-- The full target is recorded as a proposition until the global proof is available. -/
def LowerBoundGoal (r : ℕ) : Prop :=
  4 ≤ r → Nonempty V → (∀ v, 0 < G.degree v) → InducedStarFree G r →
    2 * (Fintype.card V : ℝ) / (r : ℝ)^2 < modRandic G

#print axioms closed_double_count
#print axioms charge_per_pair
#print axioms square_tangent
#print axioms capped_case
#print axioms middle_case
#print axioms high_case

end
end X02
