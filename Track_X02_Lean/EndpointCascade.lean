import X02

open Finset Filter Topology
namespace X02

/-- At a support vertex, any two distinct neighbours other than its leaf
must be adjacent: otherwise the three neighbours induce a claw. -/
theorem support_neighbours_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hclaw : InducedStarFree G 3)
    {s l x y : V} (hsl : G.Adj s l) (hl : G.degree l = 1)
    (hx : G.Adj s x) (hy : G.Adj s y) (hxl : x ≠ l) (hyl : y ≠ l)
    (hxy : x ≠ y) : G.Adj x y := by
  classical
  have hone : (G.neighborFinset l).card = 1 := by
    rw [G.card_neighborFinset_eq_degree, hl]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hone
  have onlySupport (z : V) (hz : G.Adj l z) : z = s := by
    have hz' := (G.mem_neighborFinset l z).mpr hz
    have hs' := (G.mem_neighborFinset l s).mpr hsl.symm
    rw [ha, Finset.mem_singleton] at hz' hs'
    exact hz'.trans hs'.symm
  have nlx : ¬ G.Adj l x := fun e => hx.ne (onlySupport x e).symm
  have nly : ¬ G.Adj l y := fun e => hy.ne (onlySupport y e).symm
  by_contra nxy
  let t : Finset V := {l,x,y}
  have sub : t ⊆ G.neighborFinset s := by
    intro z hz
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h <;> subst z <;> apply (G.mem_neighborFinset s _).mpr <;> assumption
  have ind : ∀ u ∈ t, ∀ v ∈ t, u ≠ v → ¬ G.Adj u v := by
    intro u hu v hv huv
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hu hv
    have nxl : ¬ G.Adj x l := fun e => nlx e.symm
    have nyl : ¬ G.Adj y l := fun e => nly e.symm
    have nyx : ¬ G.Adj y x := fun e => nxy e.symm
    grind
  have small := hclaw s t sub ind
  have size : t.card = 3 := by simp [t, hxl.symm, hyl.symm, hxy]
  omega

/-- Outer limit of the explicit fixed-depth expression. The separate task
of realizing each fixed-depth limit by actual connected graphs remains. -/
theorem cascade_depth_limit (r : ℝ) (hr : 3 ≤ r) :
    Tendsto (fun L : ℕ =>
      2/r^2 + (r-2)^2 / (2*r^2*(r*2^L-1))) atTop (𝓝 (2/r^2)) := by
  have hp : Tendsto (fun L : ℕ => (2 : ℝ)^L) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hi := (tendsto_mul_add_inv_atTop_nhds_zero r (-1) (by linarith : r ≠ 0)).comp hp
  have hi' : Tendsto (fun L : ℕ => (r*2^L-1)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def, sub_eq_add_neg] using hi
  have hlim := (tendsto_const_nhds (x := (2 : ℝ)/r^2)).add
    ((tendsto_const_nhds (x := (r-2)^2 / (2*r^2))).mul hi')
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hlim

#print axioms support_neighbours_adj
#print axioms cascade_depth_limit
end X02
