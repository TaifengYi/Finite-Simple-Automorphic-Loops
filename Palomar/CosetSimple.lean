module

public import Palomar.DiagonalTransfer
import Palomar.SimpleAction

/-! # Normal subgroups and transfer in an automorphism group containing the inner group -/

@[expose] public section

namespace Palomar.Diagonal

open Subgroup

/-- Every nontrivial normal subgroup contains the inner automorphisms. Their
centralizer in the full automorphism group is trivial. -/
theorem normal_centralizer {T : Type*} [Group T] [Finite T] [IsSimpleGroup T]
    (hna : ¬ IsMulCommutative T) (H : Subgroup (MulAut T))
    (hi : (MulAut.conj : T →* MulAut T).range ≤ H)
    (N : Subgroup H) (hn : N.Normal) (hne : N ≠ ⊥) :
    centralizer (N : Set H) = ⊥ := by
  have hnon : ∃ a ∈ N.map H.subtype, a ≠ 1 := by
    by_contra! he
    exact hne ((N.map_eq_bot_iff_of_injective H.subtype_injective).mp
      ((eq_bot_iff_forall _).mpr he))
  have hnorm (k : T) : ∀ a ∈ N.map H.subtype,
      MulAut.conj k * a * (MulAut.conj k)⁻¹ ∈ N.map H.subtype := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, hn.conj_mem a ha ⟨MulAut.conj k, hi ⟨k, rfl⟩⟩, rfl⟩
  rw [eq_bot_iff_forall]
  intro g hg
  apply Subtype.ext
  apply centralizes_inner_trivial hna
  intro k
  obtain ⟨a, ha, he⟩ := contains_inner hna _ hnon hnorm k
  rw [← he]
  exact mul_inv_eq_iff_eq_mul.mpr (congrArg Subtype.val (hg a ha).symm)

variable {T : Type*} [Group T] [Finite T] [IsSimpleGroup T]
    (hna : ¬ IsMulCommutative T) (H : Subgroup (MulAut T))
    (hi : (MulAut.conj : T →* MulAut T).range ≤ H)

include hna hi

/-- A nontrivial normal 2-subgroup would have nontrivial center. -/
theorem normal_two (N : Subgroup H) (hn : N.Normal) (hp : IsPGroup 2 N) : N = ⊥ := by
  by_contra hne
  have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hne
  have := hp.center_nontrivial
  obtain ⟨z, hz⟩ := exists_ne (1 : center N)
  have hm : z.val.val ∈ centralizer (N : Set H) :=
    fun a ha => congrArg Subtype.val (mem_center_iff.mp z.property ⟨a, ha⟩)
  rw [normal_centralizer hna H hi N hn hne, mem_bot] at hm
  exact hz (Subtype.ext (Subtype.ext hm))

/-- Burnside transfer kills the embedded simple group because a finite
nonabelian simple group cannot embed in a 2-group. -/
theorem transfer_odd (P : Sylow 2 H)
    (hp : normalizer (P : Set H) ≤ centralizer (P : Set H)) : Odd (Nat.card T) := by
  let i : T →* H := MulAut.conj.codRestrict H (fun t => hi ⟨t, rfl⟩)
  have hinj : Function.Injective i :=
    fun _ _ he => inner_injective hna (congrArg Subtype.val he)
  let f := MonoidHom.transferSylow P hp
  have hk : (f.comp i).ker = ⊤ := by
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left
    intro hb
    have ht := P.isPGroup.of_injective _ ((f.comp i).ker_eq_bot_iff.mp hb)
    exact ht.bot_lt_center.ne' (center_trivial hna)
  have hm (t : T) : i t ∈ f.ker := (eq_top_iff' _).mp hk t
  have hd := card_dvd_of_injective (i.codRestrict f.ker hm)
    (fun _ _ he => hinj (congrArg Subtype.val he))
  exact Nat.not_even_iff_odd.mp fun he =>
    MonoidHom.not_dvd_card_ker_transferSylow P hp ((even_iff_two_dvd.mp he).trans hd)

end Palomar.Diagonal
