module

public import Mathlib.GroupTheory.Solvable

/-!
# Excluding solvable normal subgroups via the derived series
-/

@[expose] public section

namespace Palomar

open Subgroup
open scoped commutatorElement

/-- If a group has no nontrivial abelian normal subgroup, it has no
nontrivial solvable normal subgroup either. -/
theorem normal_nonsolvable_of_nonabelian {G : Type*} [Group G]
    (hr : ∀ {U : Subgroup G}, U.Normal → U ≠ ⊥ → ¬IsMulCommutative U)
    {S : Subgroup G} (hsn : S.Normal) (hne : S ≠ ⊥) : ¬ Group.IsSolvable S := by
  intro hsol
  obtain ⟨n, hn'⟩ := Group.isSolvable_def S |>.mp hsol
  let D (i : ℕ) := (Subgroup.derivedSeries S i).map S.subtype
  have h₀ : D 0 = S := by unfold D; rw [Subgroup.derivedSeries_zero, Subgroup.map_top, S.subtype_range]
  have hstep (i : ℕ) : D (i+1) = ⁅D i, D i⁆ := by
    unfold D
    rw [Subgroup.derivedSeries_succ, map_commutator]
  have normal (i : ℕ) : (D i).Normal := by
    induction i with
    | zero => rwa [h₀]
    | succ i ih => rw [hstep]; exact commutator_normal _ _
  have nontrivial (i : ℕ) : D i ≠ ⊥ := by
    induction i with
    | zero => rwa [h₀]
    | succ i ih =>
      intro he
      rw [hstep, commutator_eq_bot_iff_le_centralizer] at he
      apply hr (normal i) ih
      rw [isMulCommutative_iff]
      exact fun x y => Subtype.ext (mem_centralizer_iff.mp (he y.2) x x.2)
  exact nontrivial n (by unfold D; rw [hn', Subgroup.map_bot])

end Palomar
