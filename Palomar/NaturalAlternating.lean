module

public import Palomar.Inversion
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# The natural alternating action

In an automorphic loop an inner mapping fixing two elements fixes their
product. In degree at least six, the natural alternating group contains a
three-cycle violating this property.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv

variable {Q : Type*} [Fintype Q] [DecidableEq Q] (L : Loop Q)

/-- No natural alternating action in the multiplication group in degree at least six. -/
theorem no_alternating_natural (ha : L.Automorphic) (hn : 6 ≤ Fintype.card Q)
    (h : alternatingGroup Q ≤ L.mlt) : False := by
  have fresh (l : List Q) (hl : l.length ≤ 5) : ∃ z : Q, z ∉ l := by
    have hc : l.toFinset.card < (Finset.univ : Finset Q).card := by
      rw [Finset.card_univ]
      exact lt_of_le_of_lt ((List.toFinset_card_le _).trans hl) hn
    obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    exact ⟨z, by simpa using hz⟩
  obtain ⟨x, hx⟩ := fresh [L.e] (by simp)
  obtain ⟨y, hy⟩ := fresh [L.e, x, L.inv x] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx hy
  let z := L.mul x y
  have hez : L.e ≠ z := fun hz => hy.2.2 (L.inv_eq_of_mul_eq hz.symm).symm
  have hxz : x ≠ z := fun hz => hy.1 (L.left_cancel (hz.symm.trans (L.mul_one _).symm))
  have hyz : y ≠ z := fun hz => hx (L.right_cancel (hz.symm.trans (L.one_mul _).symm))
  obtain ⟨u, hu⟩ := fresh [L.e, x, y, z] (by simp)
  obtain ⟨v, hv⟩ := fresh [L.e, x, y, z, u] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu hv
  let g := swap z u * swap z v
  have hg : g ∈ alternatingGroup Q :=
    Perm.mul_mem_alternatingGroup_of_isSwap ⟨z, u, Ne.symm hu.2.2.2, rfl⟩
      ⟨z, v, Ne.symm hv.2.2.2.1, rfl⟩
  have hfix (a : Q) (ha : a ≠ z) (hb : u ≠ a) (hc : v ≠ a) : g a = a := by
    unfold g
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne ha hc.symm,
      swap_apply_of_ne_of_ne ha hb.symm]
  have hz : g z = z := by
    change g (L.mul x y) = L.mul x y
    rw [ha g (h hg) (hfix _ hez hu.1 hv.1), hfix _ hxz hu.2.1 hv.2.1,
      hfix _ hyz hu.2.2.1 hv.2.2.1]
  apply hv.2.2.2.1
  simpa only [g, Perm.mul_apply, swap_apply_left,
    swap_apply_of_ne_of_ne hv.2.2.2.1 hv.2.2.2.2] using hz

end Palomar.Loop
