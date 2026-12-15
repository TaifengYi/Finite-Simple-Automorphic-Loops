module

public import Palomar.Labels
public import Palomar.OrbitSimple

/-!
# Restricting inversion labels along a homomorphism

For descent we use the preimage of the identity orbit in the fixed subloop.
This realizes the quotient and orbit steps in the opposite order. In particular,
it avoids identifying a quotient set with a set of automorphisms by convention.
-/

@[expose] public section

namespace Palomar

open Equiv

variable {Q Y K : Type*} [Group K]

theorem self_mem_innerClass (j : MulAut K) : j ∈ innerClass j :=
  ⟨1, by simp⟩

theorem innerClass_conj {j b : MulAut K} (hb : b ∈ innerClass j) (k : K) :
    MulAut.conj k * b * (MulAut.conj k)⁻¹ ∈ innerClass j := by
  obtain ⟨z, rfl⟩ := hb
  exact ⟨k * z, by simp [mul_assoc]⟩

theorem innerClass_preserved {a j : MulAut K} (h : a * j * a⁻¹ ∈ innerClass j)
    {b : MulAut K} (hb : b ∈ innerClass j) :
    a * b * a⁻¹ ∈ innerClass j := by
  obtain ⟨k, rfl⟩ := hb
  have h' := innerClass_conj h (a k)
  rw [← conjugate_inner] at h'
  simpa [mul_assoc] using h'

namespace Loop

variable {L : Loop Q} {M : Loop Y}

theorem AffineMap.of_injective {g : Perm Q} {p : Perm Y} {f : Q → Y}
    (hp : M.AffineMap p) (hf : L.Hom M f) (hi : Function.Injective f)
    (h : ∀ x, f (g x) = p (f x)) : L.AffineMap g := by
  obtain ⟨b, hb, hpb⟩ := hp
  let a := (L.left (g L.e))⁻¹ * g
  have hba (x) : f (a x) = b (f x) := by
    apply M.left_cancel (x := f (g L.e))
    rw [← hf]
    change f (L.left (g L.e) ((L.left (g L.e)).symm (g x))) = _
    rw [Equiv.apply_symm_apply, h x, h L.e, hf.map_one]
    exact hpb _
  refine ⟨a, ?_, fun x => ((L.left (g L.e)).apply_symm_apply (g x)).symm⟩
  intro x y
  apply hi
  rw [hba, hf x y, hb, hf, hba, hba]

/-- A local quotient of the inversion extension. The ambient group can be
larger than the generated subgroup, which is useful for restrictions of
existing homomorphisms. -/
structure LocalAction (L : Loop Q) (ha : L.Automorphic) (S : Subgroup (Perm Q))
    (K : Type*) [Group K] where
  sub : S ≤ L.mlt
  fixes : L.e ∈ fixed S
  U : Subgroup (Perm Q)
  incl : L.localGroup S ≤ U
  inv_mem : L.inversion ha ∈ U
  φ : U →* MulAut K
  inner : ∀ k : K, ∃ c : L.localGroup S, φ ⟨c, incl c.property⟩ = MulAut.conj k

variable {ha : L.Automorphic} {S : Subgroup (Perm Q)}

namespace LocalAction

variable (A : LocalAction L ha S K)

/-- Total extension for writing expressions before proving subgroup membership. -/
noncomputable def act (c : Perm Q) : MulAut K := by
  classical
  exact if h : c ∈ A.U then A.φ ⟨c, h⟩ else 1

theorem act_eq {c : Perm Q} (hc : c ∈ A.U) : A.act c = A.φ ⟨c, hc⟩ := by
  classical
  simp [act, hc]

theorem act_conj {c g : Perm Q} (hc : c ∈ A.U) (hg : g ∈ A.U) :
    A.act (c * g * c⁻¹) = A.act c * A.act g * (A.act c)⁻¹ := by
  rw [A.act_eq (A.U.mul_mem (A.U.mul_mem hc hg) (A.U.inv_mem hc)), A.act_eq hc,
    A.act_eq hg, ← map_inv, ← map_mul, ← map_mul]
  rfl

noncomputable def j : MulAut K := A.act (L.inversion ha)

noncomputable def d (x : Q) : MulAut K := A.act (L.label ha x)

@[simp] theorem base : A.d L.e = A.j := by simp [d, j]

theorem label_mem {x : Q} (hx : x ∈ fixed S) : L.label ha x ∈ A.U := by
  have ht := A.incl (L.fixed_translations ha A.sub A.fixes hx).1
  exact A.U.mul_mem (A.U.mul_mem ht A.inv_mem) (A.U.inv_mem ht)

theorem equivariant {g : Perm Q} (hg : g ∈ L.localGroup S) {x : Q} (hx : x ∈ fixed S) :
    A.d (g x) = A.act g * A.d x * (A.act g)⁻¹ := by
  rw [d, L.label_equivariant ha hg.1, A.act_conj (A.incl hg) (A.label_mem hx)]
  rfl

theorem inverse {x : Q} (hx : x ∈ fixed S) :
    A.d (L.inv x) = A.j * A.d x * A.j⁻¹ := by
  rw [d, L.label_inversion, A.act_conj A.inv_mem (A.label_mem hx)]
  rfl

/-- Preimage in the fixed subloop of the K-orbit of the base label. -/
def carrier : Set Q := {x | x ∈ fixed S ∧ A.d x ∈ innerClass A.j}

theorem one_mem : L.e ∈ A.carrier := ⟨A.fixes, A.base.symm ▸ self_mem_innerClass A.j⟩

theorem map_carrier {c : Perm Q} (hc : c ∈ L.localGroup S) (he : c L.e ∈ A.carrier)
    {x : Q} (hx : x ∈ A.carrier) : c x ∈ A.carrier := by
  refine ⟨L.fixed_map hc hx.1, ?_⟩
  have ht := he.2
  rw [A.equivariant hc A.fixes, A.base] at ht
  rw [A.equivariant hc hx.1]
  exact innerClass_preserved ht hx.2

theorem closed : ∀ ⦃x y⦄, x ∈ A.carrier → y ∈ A.carrier → L.mul x y ∈ A.carrier := by
  intro x y hx hy
  exact A.map_carrier (L.fixed_translations ha A.sub A.fixes hx.1).1 (by simpa using hx) hy

theorem inner_lift (k : K) : ∃ c ∈ L.localGroup S, A.act c = MulAut.conj k ∧
    c L.e ∈ A.carrier := by
  obtain ⟨c, hc⟩ := A.inner k
  have he := (A.act_eq (A.incl c.property)).trans hc
  refine ⟨c, c.property, he, L.fixed_map c.property A.fixes, ?_⟩
  rw [A.equivariant c.property A.fixes, A.base, he]
  exact ⟨k, rfl⟩

noncomputable def proj (x : A.carrier) : innerClass A.j := ⟨A.d x, x.property.2⟩

theorem proj_surj : Function.Surjective A.proj := by
  rintro ⟨b, k, rfl⟩
  obtain ⟨c, hc, he, hc'⟩ := A.inner_lift k
  refine ⟨⟨c L.e, hc'⟩, Subtype.ext ?_⟩
  change A.d (c L.e) = _
  rw [A.equivariant hc A.fixes, A.base, he]

theorem size_bound [Finite Q] : Nat.card (innerClass A.j) ≤ Nat.card (fixed S) := by
  let i : A.carrier → fixed S := fun x => ⟨x, x.2.1⟩
  exact (Nat.card_le_card_of_surjective _ A.proj_surj).trans
    (Nat.card_le_card_of_injective i fun _ _ h => Subtype.ext (congrArg (fun x : fixed S => (x : Q)) h))

variable [Finite Q]

noncomputable def source : Loop A.carrier := L.restrict A.carrier A.one_mem A.closed

theorem source_hom : A.source.Hom L Subtype.val := fun _ _ => rfl

theorem source_automorphic : A.source.Automorphic :=
  automorphic_of_injective ha _ Subtype.val_injective A.source_hom

theorem source_left (x : A.carrier) :
    Induces (A.d ∘ Subtype.val) (A.act (L.left x)) (A.source.left x) :=
  fun y => A.equivariant (L.fixed_translations ha A.sub A.fixes x.property.1).1 y.property.1

theorem source_right (x : A.carrier) :
    Induces (A.d ∘ Subtype.val) (A.act (L.right x)) (A.source.right x) :=
  fun y => A.equivariant (L.fixed_translations ha A.sub A.fixes x.property.1).2 y.property.1

theorem source_induces {g : Perm A.carrier} (hg : g ∈ A.source.mlt) :
    ∃ a, Induces (A.d ∘ Subtype.val) a g := by
  refine A.source.mlt_induction (P := fun g => ∃ a, Induces (A.d ∘ Subtype.val) a g)
    (fun x => ⟨_, A.source_left x⟩) (fun x => ⟨_, A.source_right x⟩)
    ⟨_, Induces.one _⟩ ?_ ?_ hg
  · rintro a b ⟨_, ha'⟩ ⟨_, hb'⟩
    exact ⟨_, ha'.mul hb'⟩
  · rintro a ⟨_, ha'⟩
    exact ⟨_, ha'.inv⟩

theorem proj_invariant : A.source.Invariant (fun x y => A.proj x = A.proj y) := by
  intro g hg x y hxy
  obtain ⟨a, h⟩ := A.source_induces hg
  have he : (A.d ∘ Subtype.val) x = (A.d ∘ Subtype.val) y := congrArg Subtype.val hxy
  apply Subtype.ext
  exact (h x).trans ((congrArg (fun z => a * z * a⁻¹) he).trans (h y).symm)

noncomputable def target : Loop (innerClass A.j) :=
  A.source.ofSurjective A.proj A.proj_surj A.proj_invariant

theorem proj_hom : A.source.Hom A.target A.proj :=
  A.source.hom_ofSurjective A.proj _ _

theorem target_automorphic : A.target.Automorphic :=
  automorphic_of_surjective A.source_automorphic _ A.proj_surj A.proj_hom

theorem target_base : A.target.e.val = A.j := A.base

theorem target_inverse (x y : innerClass A.j) (hxy : A.target.mul x y = A.target.e) :
    y.val = A.j * x.val * A.j⁻¹ := by
  obtain ⟨z, rfl⟩ := A.proj_surj x
  have h : A.target.inv (A.proj z) = A.proj (A.source.inv z) := by
    apply A.target.inv_eq_of_mul_eq
    rw [← A.proj_hom, A.source.mul_inv, A.proj_hom.map_one]
  have he : L.inv z = (A.source.inv z).val :=
    L.inv_eq_of_mul_eq (congrArg Subtype.val (A.source.mul_inv z))
  rw [← A.target.inv_eq_of_mul_eq hxy, h]
  change A.d (A.source.inv z).val = _
  rw [← he, A.inverse z.2.1]
  rfl

theorem target_inner (k : K) :
    ∃ g : Perm (innerClass A.j), A.target.AffineMap g ∧
      Induces Subtype.val (MulAut.conj k) g := by
  obtain ⟨c, hc, he, hce⟩ := A.inner_lift k
  let b : A.carrier → A.carrier := fun x => ⟨c x, A.map_carrier hc hce x.2⟩
  have hb : Function.Injective b := by
    intro x y h
    exact Subtype.ext (c.injective (congrArg (fun x : A.carrier => (x : Q)) h))
  let p := Equiv.ofBijective b (Finite.injective_iff_bijective.mp hb)
  have hp : A.source.AffineMap p :=
    (affineMap_of_mem ha hc.1).of_injective A.source_hom Subtype.val_injective (fun _ => rfl)
  let t : innerClass A.j → innerClass A.j := fun u => ⟨_, innerClass_conj u.2 k⟩
  have ht : Function.Injective t := by
    intro u v h
    have h' : MulAut.conj (MulAut.conj k) u.val = MulAut.conj (MulAut.conj k) v.val :=
      congrArg (fun x : innerClass A.j => x.val) h
    exact Subtype.ext ((MulAut.conj _).injective h')
  have : Finite (innerClass A.j) := Finite.of_surjective _ A.proj_surj
  let g := Equiv.ofBijective t (Finite.injective_iff_bijective.mp ht)
  refine ⟨g, hp.of_surjective A.proj_hom A.proj_surj ?_, fun _ => rfl⟩
  intro x
  apply Subtype.ext
  change A.d (c x) = MulAut.conj k * A.d x * (MulAut.conj k)⁻¹
  rw [A.equivariant hc x.2.1, he]

theorem orbitData {P : MulAut K → Prop}
    (hP : ∀ c ∈ L.localGroup S, P (A.act c)) :
    A.target.OrbitData A.j Subtype.val P where
  automorphic := A.target_automorphic
  injective := Subtype.val_injective
  range_eq := Subtype.range_val
  base := A.target_base
  inverse := A.target_inverse
  left := by
    intro x
    obtain ⟨u, rfl⟩ := A.proj_surj x
    refine ⟨A.act (L.left u), hP _ (L.fixed_translations ha A.sub A.fixes u.2.1).1, ?_⟩
    intro y
    obtain ⟨v, rfl⟩ := A.proj_surj y
    rw [← A.proj_hom]
    exact A.source_left u v
  right := by
    intro x
    obtain ⟨u, rfl⟩ := A.proj_surj x
    refine ⟨A.act (L.right u), hP _ (L.fixed_translations ha A.sub A.fixes u.2.1).2, ?_⟩
    intro y
    obtain ⟨v, rfl⟩ := A.proj_surj y
    rw [← A.proj_hom]
    exact A.source_right u v
  inner := A.target_inner

/-- Theorem 5, with the entire inner orbit as the simple loop. -/
theorem descent [IsSimpleGroup K] (hn : ¬ IsMulCommutative K) (hj : A.j ≠ 1) :
    A.target.Simple ∧ ¬ A.target.Associative ∧
      ∃ ι : K →* Perm (innerClass A.j), A.target.SocleAction A.target_automorphic A.j ι := by
  have h := A.orbitData (P := fun _ => True) (fun _ _ => trivial)
  have hs := h.socleAction hn hj
  exact ⟨hs.simple, hs.nonassociative hn, _, hs⟩

/-- Corollary 7, without a monotonicity assumption on simple group orders. -/
theorem strict_descent [IsSimpleGroup K] (hn : ¬ IsMulCommutative K)
    (hj : A.j ≠ 1) (hs : S ≠ ⊥) :
    A.target.Automorphic ∧ A.target.Simple ∧ ¬ A.target.Associative ∧
      Nat.card (innerClass A.j) < Nat.card Q := by
  obtain ⟨h₁, h₂, _⟩ := A.descent hn hj
  exact ⟨A.target_automorphic, h₁, h₂, A.size_bound.trans_lt (fixed_card_lt hs)⟩

end LocalAction

end Loop

end Palomar
