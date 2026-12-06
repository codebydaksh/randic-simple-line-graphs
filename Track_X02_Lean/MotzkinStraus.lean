import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

namespace X02.MotzkinStraus
open Finset
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One oriented edge contribution. The diagonal vanishes in a simple graph. -/
def entry (w : V → ℝ) (a b : V) : ℝ :=
  if G.Adj a b then w a * w b else 0

/-- Twice the unordered weighted edge sum on s. -/
def ordered (s : Finset V) (w : V → ℝ) : ℝ :=
  ∑ x ∈ s, ∑ y ∈ s, entry G w x y

private def influence (s : Finset V) (w : V → ℝ) (v : V) : ℝ :=
  ∑ y ∈ s, if G.Adj v y then w y else 0

private lemma entry_symm (w : V → ℝ) (a b : V) :
    entry G w a b = entry G w b a := by
  by_cases h : G.Adj a b
  · simp [entry, h, h.symm, mul_comm]
  · have h' : ¬ G.Adj b a := fun e => h e.symm
    simp [entry, h, h']

private lemma row (s : Finset V) (w : V → ℝ) (v : V) :
    (∑ y ∈ s, entry G w v y) = w v * influence G s w v := by
  unfold influence
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : G.Adj v y <;> simp [entry, h]

private lemma insert_ordered (s : Finset V) (v : V) (hv : v ∉ s) (w : V → ℝ) :
    ordered G (insert v s) w = ordered G s w + 2 * w v * influence G s w v := by
  have col : (∑ x ∈ s, entry G w x v) = ∑ x ∈ s, entry G w v x :=
    Finset.sum_congr rfl (fun x _ => entry_symm G w x v)
  have diag : entry G w v v = 0 := by simp [entry]
  simp only [ordered, Finset.sum_insert hv, diag, zero_add, Finset.sum_add_distrib]
  rw [col, row]
  ring

private lemma ordered_congr (s : Finset V) (u w : V → ℝ)
    (h : ∀ x ∈ s, u x = w x) : ordered G s u = ordered G s w := by
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  simp only [entry, h x hx, h y hy]

/-- Compress two nonadjacent vertices into the one with greater influence on t. -/
private lemma compress (t : Finset V) (a b : V) (ha : a ∉ t) (hb : b ∉ t)
    (hab : a ≠ b) (hn : ¬ G.Adj a b) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hle : influence G t w b ≤ influence G t w a) :
    ∃ u : V → ℝ, (∀ x, 0 ≤ u x) ∧
      (∑ x ∈ insert a t, u x) = (∑ x ∈ insert b (insert a t), w x) ∧
      ordered G (insert b (insert a t)) w ≤ ordered G (insert a t) u := by
  let u (x : V) : ℝ := if x = a then w a + w b else w x
  have hu (x : V) (hx : x ∈ t) : u x = w x := by
    have hx' : x ≠ a := fun e => ha (e ▸ hx)
    simp [u, hx']
  have ua : u a = w a + w b := by simp [u]
  have hi : b ∉ insert a t := by simp [hab.symm, hb]
  have hdeg : influence G t u a = influence G t w a := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [hu x hx]
  have hn' : ¬ G.Adj b a := fun e => hn e.symm
  have hbdeg : influence G (insert a t) w b = influence G t w b := by
    simp [influence, ha, hn']
  refine ⟨u, ?_, ?_, ?_⟩
  · intro x
    by_cases e : x = a
    · subst x
      rw [ua]
      exact add_nonneg (hw a) (hw b)
    · simpa [u, e] using hw x
  · simp only [Finset.sum_insert hi, Finset.sum_insert ha, ua]
    rw [Finset.sum_congr rfl hu]
    ring
  · rw [insert_ordered G _ b hi, insert_ordered G t a ha w,
        insert_ordered G t a ha u, ordered_congr G t u w hu, hbdeg, hdeg, ua]
    nlinarith only [mul_nonneg (hw b) (sub_nonneg.mpr hle)]

private lemma on_clique (s : Finset V) (w : V → ℝ) (hc : G.IsClique (s : Set V)) :
    ordered G s w + (∑ x ∈ s, w x ^ 2) = (∑ x ∈ s, w x)^2 := by
  have hrow (x : V) (hx : x ∈ s) :
      (∑ y ∈ s, entry G w x y) + w x ^ 2 = w x * (∑ y ∈ s, w y) := by
    have off : (∑ y ∈ s.erase x, entry G w x y) =
        ∑ y ∈ s.erase x, w x * w y := by
      apply Finset.sum_congr rfl
      intro y hy
      exact if_pos (hc hx (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm)
    have split := Finset.sum_erase_add s (fun y => entry G w x y) hx
    have split' := Finset.sum_erase_add s (fun y => w x * w y) hx
    rw [Finset.mul_sum]
    have diag : entry G w x x = 0 := by simp [entry]
    rw [diag, add_zero, off] at split
    nlinarith only [split, split']
  unfold ordered
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hrow, ← Finset.sum_mul]
  ring

private theorem scaled [Fintype V] (m : ℕ) (hm : 1 ≤ m) (hω : G.cliqueNum ≤ m)
    (s : Finset V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (m : ℝ) * ordered G s w ≤ ((m : ℝ)-1) * (∑ x ∈ s, w x)^2 := by
  induction hsize : s.card using Nat.strong_induction_on generalizing s w with | _ n ih =>
    by_cases hc : G.IsClique (s : Set V)
    · have hcard : (s.card : ℝ) ≤ m := by exact_mod_cast hc.card_le_cliqueNum.trans hω
      have hs := sq_sum_le_card_mul_sum_sq (s := s) (f := w)
      have hd : 0 ≤ ∑ x ∈ s, w x ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg (w x))
      have cs := hs.trans (mul_le_mul_of_nonneg_right hcard hd)
      have e := on_clique G s w hc
      nlinarith only [cs, congrArg (fun z : ℝ => (m : ℝ)*z) e]
    · have bad : ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ¬ G.Adj a b := by
        by_contra h
        apply hc
        intro a ha b hb hab
        by_contra e
        exact h ⟨a, ha, b, hb, hab, e⟩
      obtain ⟨a, ha, b, hb, hab, hn⟩ := bad
      let t := (s.erase a).erase b
      have at' : a ∉ t := by simp [t]
      have bt' : b ∉ t := by simp [t]
      have repr : insert b (insert a t) = s := by
        ext x
        simp only [t, Finset.mem_insert, Finset.mem_erase]
        grind
      have repr' : insert a (insert b t) = s := by rw [Finset.insert_comm, repr]
      have smaller (v z : V) (hz : z ∉ insert v t) (e : insert z (insert v t) = s) :
          (insert v t).card < s.card := by
        rw [← e, Finset.card_insert_of_notMem hz]
        omega
      have step : ∃ (q : Finset V) (u : V → ℝ), q.card < s.card ∧
          (∀ x, 0 ≤ u x) ∧ (∑ x ∈ q, u x) = (∑ x ∈ s, w x) ∧
          ordered G s w ≤ ordered G q u := by
        rcases le_total (influence G t w b) (influence G t w a) with h | h
        · obtain ⟨u, hu, hmass, he⟩ := compress G t a b at' bt' hab hn w hw h
          rw [repr] at hmass he
          exact ⟨_, u, smaller a b (by simp [hab.symm, bt']) repr, hu, hmass, he⟩
        · obtain ⟨u, hu, hmass, he⟩ := compress G t b a bt' at' hab.symm
            (fun e => hn e.symm) w hw h
          rw [repr'] at hmass he
          exact ⟨_, u, smaller b a (by simp [hab, at']) repr', hu, hmass, he⟩
      obtain ⟨q, u, hlt, hu, heq, hle⟩ := step
      have hsmall := ih q.card (hlt.trans_le hsize.le) q u hu rfl
      rw [heq] at hsmall
      exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg m)).trans hsmall

/-- Weighted Motzkin–Straus for any finite simple graph and any nonnegative real
weights. The left side counts each unordered edge once. No normalization or
positive-total-mass assumption is required. -/
theorem weighted_motzkin_straus [Fintype V] (m : ℕ) (hm : 1 ≤ m)
    (hω : G.cliqueNum ≤ m) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ordered G Finset.univ w / 2 ≤
      ((m : ℝ)-1)/(2*(m : ℝ)) * (∑ x, w x)^2 := by
  have h := scaled G m hm hω Finset.univ w hw
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  calc
    ordered G Finset.univ w / 2 =
        ((m : ℝ) * ordered G Finset.univ w) / (2*(m : ℝ)) := by
          field_simp
    _ ≤ (((m : ℝ)-1) * (∑ x, w x)^2) / (2*(m : ℝ)) :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by ring

#print axioms weighted_motzkin_straus
end X02.MotzkinStraus
