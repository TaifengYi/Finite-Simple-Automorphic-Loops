module

public import Palomar.Socle
public import Palomar.InnerAction
public import Palomar.Radical
public import Palomar.Parity
public import Mathlib.Algebra.Group.TransferInstance

/-!
# Odd degree and the isolated-involution theorem

A fixed-point-free inversion off the identity gives an isolated involution
in the group preserving the labelling. The two group results are used only in
`even_of_group_theorems`, with separate declarations for their exact interfaces.
-/

@[expose] public section

namespace Palomar

open Equiv

/-- The isolated involution form of Glauberman's Z* theorem, in universe zero. -/
def IsolatedInvolutionTheorem : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (t : G), t ≠ 1 → t * t = 1 →
    (∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t) →
      ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧
        ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N

universe u

/-- The Feit–Thompson theorem. -/
def OddOrderTheorem : Prop :=
  ∀ (G : Type u) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G

theorem IsolatedInvolutionTheorem.apply (hz : IsolatedInvolutionTheorem)
    {G : Type u} [Group G] [Finite G] (t : G) (ht : t ≠ 1) (hs : t * t = 1)
    (hi : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t) :
    ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧
      ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N := by
  obtain ⟨A, _, _, ⟨e⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{u, 0} G
  have ht' : e t ≠ 1 := fun h => ht ((MulEquiv.map_eq_one_iff e).mp h)
  have hs' : e t * e t = 1 := by rw [← map_mul, hs, map_one]
  have hi' : ∀ a : A, (a * e t * a⁻¹) * e t = e t * (a * e t * a⁻¹) →
      a * e t * a⁻¹ = e t := by
    intro a
    obtain ⟨g, rfl⟩ := e.surjective a
    simp only [← map_inv, ← map_mul, e.injective.eq_iff]
    exact hi g
  obtain ⟨N, hn, ho, hc⟩ := hz A (e t) ht' hs' hi'
  refine ⟨N.map e.symm.toMonoidHom, hn.map _ e.symm.surjective, ?_, ?_⟩
  · rwa [Subgroup.card_map_of_injective e.symm.injective]
  · intro g
    exact ⟨_, hc (e g), by simp⟩

namespace Loop

variable {Q : Type u} (L : Loop Q) (ha : L.Automorphic)

/-- The permutations respecting the labelling include both the multiplication
group and the inversion, which is all that is needed here. -/
noncomputable def labelGroup : Subgroup (Perm Q) where
  carrier := {g | ∀ x, L.label ha (g x) = g * L.label ha x * g⁻¹}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro g h hg hh x
    change L.label ha (g (h x)) = _
    rw [hg, hh, mul_inv_rev]
    simp only [mul_assoc]
  inv_mem' := by
    intro g hg x
    have h := hg (g⁻¹ x)
    rw [show g (g⁻¹ x) = x from g.apply_symm_apply _] at h
    rw [h]
    simp [mul_assoc]

theorem le_labelGroup : L.mlt ≤ L.labelGroup ha :=
  fun _ hg => L.label_equivariant ha hg

theorem inversion_mem_labelGroup : L.inversion ha ∈ L.labelGroup ha :=
  L.label_inversion ha

theorem isolated_of_no_involution (hs : L.Simple) (hj : L.inversion ha ≠ 1)
    (hf : ∀ x, L.inv x = x → x = L.e) {g : Perm Q} (hg : g ∈ L.labelGroup ha)
    (hc : (g * L.inversion ha * g⁻¹) * L.inversion ha =
      L.inversion ha * (g * L.inversion ha * g⁻¹)) :
    g * L.inversion ha * g⁻¹ = L.inversion ha := by
  have he := hg L.e
  rw [L.label_e] at he
  rw [← he] at hc
  have hx : L.inv (g L.e) = g L.e := by
    apply L.label_injective ha hs hj
    rw [L.label_inversion, ← hc, mul_inv_cancel_right]
  rw [← he, hf _ hx, L.label_e]

/-- Without any loop involutions, Z* puts every displacement
`label x * J` in a normal subgroup of odd order. The intersection with
the multiplication group is nontrivial when inversion is nontrivial. -/
theorem odd_normal_of_no_involution [Finite Q] (hz : IsolatedInvolutionTheorem)
    (hs : L.Simple) (hj : L.inversion ha ≠ 1) (hf : ∀ x, L.inv x = x → x = L.e) :
    ∃ U : Subgroup L.mlt, U.Normal ∧ U ≠ ⊥ ∧ Odd (Nat.card U) := by
  let t : L.labelGroup ha := ⟨L.inversion ha, L.inversion_mem_labelGroup ha⟩
  have hne : t ≠ 1 := fun h => hj (congrArg Subtype.val h)
  have hsq : t * t = 1 := Subtype.ext (L.inversion_mul_self ha)
  have hi (g : L.labelGroup ha) (hc : (g * t * g⁻¹) * t = t * (g * t * g⁻¹)) :
      g * t * g⁻¹ = t :=
    Subtype.ext (L.isolated_of_no_involution ha hs hj hf g.2 (congrArg Subtype.val hc))
  obtain ⟨N, hn, ho, hc⟩ := hz.apply t hne hsq hi
  let i := Subgroup.inclusion (L.le_labelGroup ha)
  let U := N.comap i
  refine ⟨U, hn.comap i, ?_, ?_⟩
  · intro hb
    apply hj
    ext x
    have hx : (⟨L.coreStep ha x, L.coreStep_mem ha x⟩ : L.mlt) ∈ U :=
      hc (i ⟨L.left x, L.left_mem x⟩)
    have he : L.coreStep ha x = 1 :=
      congrArg Subtype.val ((Subgroup.eq_bot_iff_forall _).mp hb _ hx)
    have hx' : x = L.e := by_contra fun h => L.coreStep_ne_one ha hs hj h he
    rw [hx', inversion_apply, L.inv_e, Perm.one_apply]
  · have hr : U.map i ≤ N := by
      rintro _ ⟨g, hg, rfl⟩
      exact hg
    have hi' : Function.Injective i := Subgroup.inclusion_injective _
    rw [← Subgroup.card_map_of_injective hi']
    exact ho.of_dvd_nat (Subgroup.card_dvd_of_le hr)

include ha in
/-- The odd-order step only requires the group Z* and odd-order theorems.
This avoids the associated Bruck loop and its separate solvability theorem. -/
theorem even_of_group_theorems [Finite Q] (hz : IsolatedInvolutionTheorem)
    (ho : OddOrderTheorem.{u}) (hs : L.Simple) (hna : ¬ L.Associative) :
    Even (Nat.card Q) := by
  by_contra he
  have hf (x) (hx : L.inv x = x) : x = L.e := by
    by_contra hn
    exact he (L.even_of_involution ha hn (by simpa only [hx] using L.mul_inv x))
  have hj : L.inversion ha ≠ 1 := by
    intro h
    apply hna
    intro x y z
    have hx (w) : w = L.e := hf w (Equiv.congr_fun h w)
    exact (hx _).trans (hx _).symm
  obtain ⟨U, hn, hne, hodd⟩ := L.odd_normal_of_no_involution ha hz hs hj hf
  exact normal_nonsolvable_of_nonabelian (L.normal_nonabelian ha hs hna) hn hne (ho U hodd)

end Loop

end Palomar
