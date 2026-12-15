module

public import Palomar.MultipleClass
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Automorphisms permuting direct factors

An epimorphism from a finite product of simple groups to a nonabelian simple
group is an isomorphism on a single factor and kills the others. In particular
automorphisms of powers of a nonabelian simple group permute its factors.
-/

@[expose] public section

namespace Palomar

open Equiv

variable {I : Type*} {K : I → Type*} [∀ i, Group (K i)]

theorem factor_of_simple_quotient [Finite I] [∀ i, IsSimpleGroup (K i)]
    {T : Type*} [Group T] [IsSimpleGroup T] (hna : ¬IsMulCommutative T)
    (f : (∀ i, K i) →* T) (hf : Function.Surjective f) :
    ∃ i, ∃ p : K i ≃* T, ∀ t, f t = p (t i) := by
  classical
  have hnontrivial : ∃ i, ∃ x : K i, f (Pi.mulSingle i x) ≠ 1 := by
    by_contra! h
    have he : f = 1 := MonoidHom.pi_ext h
    obtain ⟨z, hz⟩ := exists_ne (1 : T)
    obtain ⟨x, rfl⟩ := hf z
    exact hz (by rw [he]; rfl)
  obtain ⟨i, x, hx⟩ := hnontrivial
  let p := f.comp (MonoidHom.mulSingle K i)
  have hp : p x ≠ 1 := hx
  have hinj : Function.Injective p := by
    apply (MonoidHom.ker_eq_bot_iff p).mp
    exact (Subgroup.Normal.eq_bot_or_eq_top p.ker).resolve_right
      (fun h => hp (MonoidHom.mem_ker.mp (h ▸ Subgroup.mem_top x)))
  have hn : p.range.Normal := by
    constructor
    rintro _ ⟨u, rfl⟩ y
    obtain ⟨t, rfl⟩ := hf y
    refine ⟨t i * u * (t i)⁻¹, ?_⟩
    change f (Pi.mulSingle i _) = f t * f (Pi.mulSingle i u) * (f t)⁻¹
    rw [← map_inv, ← map_mul, ← map_mul]
    apply congrArg f
    funext j
    by_cases hji : j = i
    · subst j; simp
    simp [Pi.mulSingle_eq_of_ne hji]
  have hsurj : Function.Surjective p := by
    apply MonoidHom.range_eq_top.mp
    apply (Subgroup.Normal.eq_bot_or_eq_top p.range).resolve_left
    intro he
    have hmem : p x ∈ p.range := ⟨x, rfl⟩
    exact hp (Subgroup.mem_bot.mp (he ▸ hmem))
  have hcenter : Subgroup.center T = ⊥ :=
    (Subgroup.Normal.eq_bot_or_eq_top (Subgroup.center T)).resolve_right
      (mt Subgroup.center_eq_top_iff.mp hna)
  have hfactor : f = p.comp (Pi.evalMonoidHom K i) := by
    apply MonoidHom.pi_ext
    intro j z
    by_cases hij : i = j
    · subst j; simp [p]
    have hz : f (Pi.mulSingle j z) ∈ Subgroup.center T := by
      rw [Subgroup.mem_center_iff]
      intro t
      obtain ⟨w, rfl⟩ := hsurj t
      exact ((Pi.mulSingle_commute (f := K) hij w z).map f).eq
    rw [hcenter, Subgroup.mem_bot] at hz
    simp [hz, Pi.mulSingle_eq_of_ne hij]
  exact ⟨i, MulEquiv.ofBijective p ⟨hinj, hsurj⟩, fun t => DFunLike.congr_fun hfactor t⟩

/-- All factors may vary, provided they are nonabelian simple. -/
theorem simple_product_permutesFactors [Finite I] [∀ i, IsSimpleGroup (K i)]
    (hna : ∀ i, ¬IsMulCommutative (K i)) (a : MulAut (∀ i, K i)) : PermutesFactors K a := by
  classical
  have hex : ∀ i, ∃ j, ∃ p : K j ≃* K i, ∀ t, a t i = p (t j) := by
    intro i
    apply factor_of_simple_quotient (hna i) ((Pi.evalMonoidHom K i).comp a.toMonoidHom)
    intro x
    obtain ⟨t, ht⟩ := a.surjective (Pi.mulSingle i x)
    exact ⟨t, by change a t i = x; rw [ht, Pi.mulSingle_eq_same]⟩
  choose σ p hp using hex
  have hinj : Function.Injective σ := by
    intro i j hij
    by_contra hne
    obtain ⟨z, hz⟩ := exists_ne (1 : K i)
    obtain ⟨t, ht⟩ := a.surjective (Pi.mulSingle i z)
    have hj : t (σ j) = 1 := by
      apply (p j).injective
      rw [← hp, ht, Pi.mulSingle_eq_of_ne (Ne.symm hne), map_one]
    have hi : t (σ i) = 1 := by rw [hij]; exact hj
    exact hz (by rw [← Pi.mulSingle_eq_same i z, ← ht, hp, hi, map_one])
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj),
    fun i => ⟨p i, hp i⟩⟩

/-- In particular, the automorphisms of a direct power have the form used
in the full diagonal and Cartesian cases of the primitive reduction. -/
theorem simple_permutesFactors {I T : Type*} [Finite I] [Group T] [IsSimpleGroup T]
    (hna : ¬IsMulCommutative T) (a : MulAut (I → T)) :
    PermutesFactors (fun _ : I => T) a :=
  simple_product_permutesFactors (K := fun _ : I => T) (fun _ => hna) a

/-- The subgroup of elements supported on coordinate `i`. -/
def factorSubgroup (K : I → Type*) [∀ i, Group (K i)] (i : I) :
    Subgroup (∀ i, K i) where
  carrier := {t | ∀ j, j ≠ i → t j = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro x y hx hy j hj
    exact (congrArg₂ (· * ·) (hx j hj) (hy j hj)).trans (one_mul 1)
  inv_mem' := by
    intro x hx j hj
    exact (congrArg Inv.inv (hx j hj)).trans inv_one

/-- For a finite product, preserving direct factors up to a prescribed
permutation gives the explicit factor isomorphisms. -/
theorem factors_of_subgroups [Finite I] (a : MulAut (∀ i, K i)) (σ : Perm I)
    (ha : ∀ i, (factorSubgroup K (σ i)).map a.toMonoidHom ≤ factorSubgroup K i) :
    ∀ i, ∃ p : K (σ i) ≃* K i, ∀ t, a t i = p (t (σ i)) := by
  classical
  have hsup (i k : I) (x : K (σ i)) (hk : k ≠ i) : a (Pi.mulSingle (σ i) x) k = 1 := by
    have he : Pi.mulSingle (σ i) x ∈ factorSubgroup K (σ i) :=
      fun _ hj => Pi.mulSingle_eq_of_ne hj x
    exact ha i (Subgroup.mem_map.mpr ⟨_, he, rfl⟩) k hk
  intro i
  let f := (Pi.evalMonoidHom K i).comp a.toMonoidHom
  let p := f.comp (MonoidHom.mulSingle K (σ i))
  have hproj : f = p.comp (Pi.evalMonoidHom K (σ i)) := by
    apply MonoidHom.pi_ext
    intro j x
    obtain ⟨k, rfl⟩ := σ.surjective j
    by_cases h : i = k
    · subst k; simp [p]
    change a (Pi.mulSingle (σ k) x) i = p (Pi.mulSingle (σ k) x (σ i))
    rw [hsup k i x h, Pi.mulSingle_eq_of_ne (σ.injective.ne h), map_one]
  have hp : ∀ t, a t i = p (t (σ i)) := fun t => DFunLike.congr_fun hproj t
  have hinj : Function.Injective p := by
    intro x y h
    have he : (Pi.mulSingle (σ i) x : ∀ k, K k) = Pi.mulSingle (σ i) y := by
      apply a.injective
      funext k
      by_cases hk : k = i
      · subst k; exact h
      exact (hsup i k x hk).trans (hsup i k y hk).symm
    simpa using congrFun he (σ i)
  have hsurj : Function.Surjective p := by
    intro z
    obtain ⟨t, ht⟩ := a.surjective (Pi.mulSingle i z)
    exact ⟨t (σ i), by rw [← hp, ht, Pi.mulSingle_eq_same]⟩
  exact ⟨MulEquiv.ofBijective p ⟨hinj, hsurj⟩, hp⟩

theorem permutesFactors_iff [Finite I] (a : MulAut (∀ i, K i)) :
    PermutesFactors K a ↔
      ∃ σ : Perm I, ∀ i, (factorSubgroup K (σ i)).map a.toMonoidHom ≤ factorSubgroup K i := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun i => ?_⟩
    rintro _ ⟨t, ht, rfl⟩ k hk
    obtain ⟨p, hp⟩ := hσ k
    change a t k = 1
    rw [hp, ht (σ k) (σ.injective.ne hk), map_one]
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, factors_of_subgroups a σ hσ⟩

theorem fixesFactors_of_subgroups [Finite I] (a : MulAut (∀ i, K i))
    (ha : ∀ i, (factorSubgroup K i).map a.toMonoidHom ≤ factorSubgroup K i) :
    ∃ j : ∀ i, MulAut (K i), ∀ t i, a t i = j i (t i) := by
  have h : ∀ i, ∃ p : MulAut (K i), ∀ t, a t i = p (t i) := factors_of_subgroups a 1 ha
  choose j hj using h
  exact ⟨j, fun t i => hj i t⟩

end Palomar
