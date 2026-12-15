module

public import Palomar.Inversion
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Inversion labels, centralizers, and fusion

The permutations in this file act on the loop itself. In particular the
identification with a conjugacy class comes before any hypothesis concerning
the socle or the classification of finite simple groups.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic)

/-- The conjugate of the inversion permutation at a point. -/
noncomputable def label (x : Q) : Perm Q :=
  L.left x * L.inversion ha * (L.left x)⁻¹

@[simp] theorem label_e : L.label ha L.e = L.inversion ha := by simp [label]

@[simp] theorem label_inv (x : Q) : (L.label ha x)⁻¹ = L.label ha x := by
  simp only [label, mul_inv_rev, _root_.inv_inv, inversion_inv, mul_assoc]

@[simp] theorem label_mul_self (x : Q) : L.label ha x * L.label ha x = 1 :=
  (congrArg (L.label ha x * ·) (L.label_inv ha x).symm).trans (mul_inv_cancel _)

theorem label_transport (g : Perm Q) (hg : g ∈ L.mlt) :
    L.label ha (g L.e) = g * L.inversion ha * g⁻¹ := by
  let q := L.left (g L.e)
  have hc := L.commute_inversion ha (L.mlt.mul_mem (L.mlt.inv_mem (L.left_mem (g L.e))) hg)
    (by rw [Perm.mul_apply, Perm.inv_eq_iff_eq]; simp)
  have hc' := congrArg (fun z => q * z * g⁻¹) hc.eq
  change q * L.inversion ha * q⁻¹ = _
  change q * (q⁻¹ * g * L.inversion ha) * g⁻¹ =
    q * (L.inversion ha * (q⁻¹ * g)) * g⁻¹ at hc'
  simpa only [mul_assoc, mul_inv_cancel, _root_.mul_one, mul_inv_cancel_left] using hc'.symm

theorem label_equivariant {g : Perm Q} (hg : g ∈ L.mlt) (x : Q) :
    L.label ha (g x) = g * L.label ha x * g⁻¹ := by
  have he := L.label_transport ha (g * L.left x) (L.mlt.mul_mem hg (L.left_mem x))
  rw [Perm.mul_apply, left_apply, L.mul_one, mul_inv_rev] at he
  rw [he]
  simp only [label, mul_assoc]

theorem label_inversion (x : Q) :
    L.label ha (L.inv x) = L.inversion ha * L.label ha x * (L.inversion ha)⁻¹ := by
  have he := L.label_transport ha (L.right (L.inv x)) (L.right_mem _)
  rw [right_apply, L.one_mul, ← L.inversion_conj_left ha x] at he
  rw [he, label, mul_inv_rev, mul_inv_rev, _root_.inv_inv]
  simp [mul_assoc]

theorem label_injective (hs : L.Simple) (hj : L.inversion ha ≠ 1) :
    Function.Injective (L.label ha) := by
  intro x y h
  have hc : Commute ((L.left y)⁻¹ * L.left x) (L.inversion ha) := by
    have he := congrArg (fun z => (L.left y)⁻¹ * z * L.left x) h
    simp only [label, mul_assoc, inv_mul_cancel, _root_.mul_one, inv_mul_cancel_left] at he
    exact (mul_assoc _ _ _).trans he
  have h' := (L.commute_inversion_iff ha hs hj
    (L.mlt.mul_mem (L.mlt.inv_mem (L.left_mem _)) (L.left_mem _))).mp hc
  rwa [Perm.mul_apply, Perm.inv_eq_iff_eq, left_apply, left_apply, L.mul_one, L.mul_one] at h'

theorem label_range (N : Subgroup (Perm Q)) (hn : N ≤ L.mlt)
    (ht : ∀ x, ∃ g ∈ N, g L.e = x) :
    Set.range (L.label ha) = {d | ∃ g ∈ N, g * L.inversion ha * g⁻¹ = d} := by
  ext d
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨g, hg, rfl⟩ := ht x
    exact ⟨g, hg, (L.label_transport ha g (hn hg)).symm⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, L.label_transport ha _ (hn hg)⟩

/-- The fixed points of a collection of permutations. -/
def fixed (S : Subgroup (Perm Q)) : Set Q := {x | ∀ s ∈ S, s x = x}

/-- The centralizer inside the multiplication group. -/
noncomputable def localGroup (S : Subgroup (Perm Q)) : Subgroup (Perm Q) :=
  L.mlt ⊓ Subgroup.centralizer (S : Set (Perm Q))

variable {S : Subgroup (Perm Q)}

theorem fixed_map {c : Perm Q} (hc : c ∈ L.localGroup S) {x : Q} (hx : x ∈ fixed S) :
    c x ∈ fixed S := by
  intro s hs
  have h := Subgroup.mem_centralizer_iff.mp hc.2 s hs
  exact (Equiv.congr_fun h x).trans (congrArg c (hx s hs))

include ha in
theorem fixed_translations (hS : S ≤ L.mlt) (he : L.e ∈ fixed S) {x : Q}
    (hx : x ∈ fixed S) : L.left x ∈ L.localGroup S ∧ L.right x ∈ L.localGroup S := by
  have h (s : Perm Q) (hs : s ∈ S) :=
    L.commute_translations (ha s (hS hs) (he s hs)) (hx s hs)
  exact ⟨⟨L.left_mem _, Subgroup.mem_centralizer_iff.mpr fun s hs => (h s hs).1.eq⟩,
    ⟨L.right_mem _, Subgroup.mem_centralizer_iff.mpr fun s hs => (h s hs).2.eq⟩⟩

include ha in
/-- Corollary 4, in its form with arbitrary base point. -/
theorem fixed_transitive (hS : S ≤ L.mlt) {x y : Q}
    (hx : x ∈ fixed S) (hy : y ∈ fixed S) :
    ∃ g ∈ L.localGroup S, g x = y := by
  let p := L.left x
  have hp : p ∈ L.mlt := L.left_mem x
  have hpx : p L.e = x := L.mul_one _
  let q := L.left (p⁻¹ y)
  have hq : q ∈ L.mlt := L.left_mem _
  refine ⟨p * q * p⁻¹, ⟨L.mlt.mul_mem (L.mlt.mul_mem hp hq) (L.mlt.inv_mem hp),
    Subgroup.mem_centralizer_iff.mpr ?_⟩, ?_⟩
  · intro s hs
    have hmem := L.mlt.mul_mem (L.mlt.mul_mem (L.mlt.inv_mem hp) (hS hs)) hp
    have hf : (p⁻¹ * s * p) L.e = L.e := by
      rw [Perm.mul_apply, Perm.mul_apply, hpx, hx s hs, Perm.inv_eq_iff_eq, hpx]
    have hf' : (p⁻¹ * s * p) (p⁻¹ y) = p⁻¹ y := by
      simp only [Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply, hy s hs]
    have hc : p⁻¹ * s * p * q = q * (p⁻¹ * s * p) :=
      (L.commute_translations (ha _ hmem hf) hf').1.eq
    have hc' := congrArg (fun z => p * z * p⁻¹) hc
    simpa only [mul_assoc, mul_inv_cancel, _root_.mul_one, mul_inv_cancel_left] using hc'
  · rw [Perm.mul_apply, Perm.mul_apply, show p⁻¹ x = L.e from Perm.inv_eq_iff_eq.mpr hpx.symm]
    change p (L.mul (p⁻¹ y) L.e) = y
    rw [L.mul_one, Perm.inv_def, Equiv.apply_symm_apply]

include ha in
/-- Corollary 8. Conjugation on the *whole* subgroup is realized by
one element of the identity stabilizer. -/
theorem fusion (hS : S ≤ L.mlt) (he : L.e ∈ fixed S)
    {g : Perm Q} (hg : g ∈ L.mlt) (hc : ∀ s ∈ S, (g * s * g⁻¹) L.e = L.e) :
    ∃ h ∈ L.mlt, h L.e = L.e ∧ ∀ s ∈ S, h * s * h⁻¹ = g * s * g⁻¹ := by
  have hx : g⁻¹ L.e ∈ fixed S := by
    intro s hs
    exact Perm.eq_inv_iff_eq.mpr (hc s hs)
  have hl := (L.fixed_translations ha hS he hx).1
  refine ⟨g * L.left (g⁻¹ L.e), L.mlt.mul_mem hg hl.1, ?_, ?_⟩
  · simp [Perm.inv_def]
  · intro s hs
    have h := Subgroup.mem_centralizer_iff.mp hl.2 s hs
    rw [mul_inv_rev, mul_assoc g, ← h, ← mul_assoc, ← mul_assoc, mul_assoc (g * s),
      mul_inv_cancel, _root_.mul_one]

theorem fixed_card_lt [Finite Q] (hne : S ≠ ⊥) : Nat.card (fixed S) < Nat.card Q := by
  have hns : ¬ Function.Surjective (Subtype.val : fixed S → Q) := by
    intro hs
    apply hne
    rw [Subgroup.eq_bot_iff_forall]
    intro s hs'
    ext x
    obtain ⟨y, rfl⟩ := hs x
    exact y.2 s hs'
  exact lt_of_not_ge fun hle => hns (Subtype.val_injective.bijective_of_nat_card_le hle).2

end Palomar.Loop
