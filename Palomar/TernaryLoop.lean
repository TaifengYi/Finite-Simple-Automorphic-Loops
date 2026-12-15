module

public import Palomar.Sandwich
public import Palomar.TernaryExtension
public import Palomar.TranslationSylow

/-!
# A trilinear operation on the auxiliary elementary abelian group

Let `M` be the points with involutory left translation. In a finite simple
automorphic loop of exponent two this set spans the auxiliary group. For
`a,b,x ∈ M`, the difference between `x` and its image under the inverse
of the inner mapping `A(a,b)` equals the difference between `b` and its
image under the square of the translation at `a+x`. This gives the
trilinear extension constructed in `Palomar.TernaryExtension`.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv

variable {Q : Type*} (L : Loop Q)

local infixl:70 " ⋆ " => L.mul
local infixl:68 " ◇ " => L.diamond
local notation "T" => L.left
local notation "A" => L.leftInner

/-- The auxiliary group in additive notation. -/
@[instance_reducible] noncomputable def diamondAddGroup
    (ha : L.Automorphic) (ht : ∀ x, x ⋆ x = L.e) : AddCommGroup Q :=
  letI : Add Q := ⟨L.diamond⟩
  letI : Zero Q := ⟨L.e⟩
  letI : Neg Q := ⟨id⟩
  {
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := L.diamond_assoc ha ht
  add_comm := L.diamond_comm ha ht
  add_zero := L.diamond_e ht
  zero_add x := (L.diamond_comm ha ht L.e x).trans (L.diamond_e ht x)
  neg_add_cancel := L.diamond_square ha ht }

/-- Points whose translation has square one. The identity is included. -/
def involutivePoints : Set Q := {x | T x * T x = 1}

local notation "M" => L.involutivePoints

theorem involutivePoints_aut {g : Perm Q} (hg : L.IsAut g) {x : Q} (hx : x ∈ M) :
    g x ∈ M := L.left_sq_conj hg hx

theorem inverse_leftInner_aut (ha : L.Automorphic) (a b : Q) :
    L.IsAut (A a b)⁻¹ :=
  ha _ (L.mlt.inv_mem (L.leftInner_mem _ _))
    (Perm.inv_eq_iff_eq.mpr (L.leftInner_base a b).symm)

variable (ha : L.Automorphic) (ht : ∀ x : Q, L.mul x x = L.e)

include ha ht

theorem mul_involutivePoints {a b : Q} (h : a ∈ M) (k : b ∈ M) : a ⋆ b = a ◇ b := by
  rw [L.mul_diamond_squares ha ht, show a ⋆ (a ⋆ b) = b from Equiv.congr_fun h b,
    show b ⋆ (b ⋆ a) = a from Equiv.congr_fun k a, L.diamond_comm ha ht]

theorem inverse_leftInner_eq {a b : Q} (h : a ∈ M) (k : b ∈ M) :
    (A a b)⁻¹ = A b a * (T (a ◇ b) * T (a ◇ b)) := by
  have hb := L.leftInner_fixes ha b a
  have ha' := L.leftInner_fixes_second h b (L.commutative_of_exponent_two ha ht) ht
  have hc := L.commute_left_of_fixed (L.leftInner_aut ha b a)
    (show A b a (a ◇ b) = a ◇ b by rw [L.map_diamond (L.leftInner_aut ha _ _), ha', hb])
  rw [← mul_assoc, hc.eq]
  have hj : T (a ◇ b) * A b a = T b * T a := by
    rw [leftInner, L.mul_involutivePoints ha ht k h, L.diamond_comm ha ht b a,
      mul_inv_cancel_left]
  rw [hj, leftInner, mul_inv_rev, mul_inv_rev, _root_.inv_inv,
    inv_eq_of_mul_eq_one_right h, inv_eq_of_mul_eq_one_right k, L.mul_involutivePoints ha ht h k]

theorem square_diamond_eq {a b : Q} (h : a ∈ M) (k : b ∈ M) :
    T (a ◇ b) * T (a ◇ b) = (A a b)⁻¹ * (A b a)⁻¹ := by
  rw [L.inverse_leftInner_eq ha ht k h, inv_mul_cancel_left, L.diamond_comm ha ht]

/-- Involutory points supply three additive arguments in the same identity. -/
theorem inverse_leftInner_difference {a b x : Q} (h : a ∈ M) (k : b ∈ M) (j : x ∈ M) :
    (A a b)⁻¹ x ◇ x = ((a ◇ x) ⋆ ((a ◇ x) ⋆ b)) ◇ b := by
  have hb := L.leftInner_fixes ha b a
  have ha' := L.leftInner_fixes_second h b (L.commutative_of_exponent_two ha ht) ht
  have h0 : A b a (T (a ◇ b) x) = b ⋆ (a ⋆ x) := by
    have hm := L.commute_left_of_fixed (L.leftInner_aut ha b a)
      (show A b a (a ◇ b) = a ◇ b by rw [L.map_diamond (L.leftInner_aut ha _ _), ha', hb])
    rw [← Perm.mul_apply, hm.eq, leftInner, L.mul_involutivePoints ha ht k h,
      L.diamond_comm ha ht b a, mul_inv_cancel_left]
    rfl
  have h1 : A b a (T (a ◇ b) x) = (A a b)⁻¹ x ◇ (a ◇ b) := by
    rw [left_apply, L.mul_diamond_squares ha ht, show x ⋆ (x ⋆ (a ◇ b)) = a ◇ b from
      Equiv.congr_fun j _, L.map_diamond (L.leftInner_aut ha _ _),
      L.map_diamond (L.leftInner_aut ha _ _), ha', hb, L.inverse_leftInner_eq ha ht h k]
    rfl
  have h2 : b ⋆ (a ⋆ x) = (a ◇ x) ◇ ((a ◇ x) ⋆ ((a ◇ x) ⋆ b)) := by
    rw [L.mul_involutivePoints ha ht h j, L.mul_diamond_squares ha ht,
      show b ⋆ (b ⋆ (a ◇ x)) = a ◇ x from Equiv.congr_fun k _]
  rw [h1, h2] at h0
  have h3 := congrArg (fun z => a ◇ z) h0
  change a ◇ ((A a b)⁻¹ x ◇ (a ◇ b)) = _ at h3
  rw [L.diamond_comm ha ht ((A a b)⁻¹ x) (a ◇ b), ← L.diamond_assoc ha ht,
    L.diamond_involutive ha ht, ← L.diamond_assoc ha ht a (a ◇ x),
    L.diamond_involutive ha ht] at h3
  have h4 := congrArg (fun z => b ◇ z) h3
  change b ◇ (b ◇ (A a b)⁻¹ x) = _ at h4
  rw [L.diamond_involutive ha ht] at h4
  rw [h4, L.diamond_comm ha ht _ x, L.diamond_comm ha ht b,
    ← L.diamond_assoc ha ht, L.diamond_involutive ha ht]

theorem involutivePoints_span [Finite Q] [Nontrivial Q] (hs : L.Simple) :
    letI := L.diamondAddGroup ha ht
    AddSubgroup.closure M = ⊤ := by
  let := L.diamondAddGroup ha ht
  let W := AddSubgroup.closure M
  have hi (g : Perm Q) (hg : g ∈ L.mlt) (he : g L.e = L.e) (x : Q) (hx : x ∈ W) : g x ∈ W := by
    have hu := ha g hg he
    exact AddSubgroup.closure_induction (p := fun v _ => g v ∈ W)
      (fun v hv => AddSubgroup.subset_closure (L.involutivePoints_aut hu hv))
      (show g L.e ∈ W by rw [he]; exact W.zero_mem)
      (fun u v _ _ hu' hv' => by
        change g (u ◇ v) ∈ W
        rw [L.map_diamond hu]
        exact W.add_mem hu' hv')
      (fun _ _ h => h) hx
  rcases L.diamond_irreducible ha ht hs W W.zero_mem
      (fun _ hu _ hv => W.add_mem hu hv) hi with h | h
  · obtain ⟨x, hx, hx'⟩ := L.exists_involutive_translation ha ht
    exact (hx (h x (AddSubgroup.subset_closure (show x ∈ M from hx')))).elim
  · exact top_unique fun x _ => h x

omit ha ht in
theorem inverse_leftInner_map {g : Perm Q} (hg : L.IsAut g) (a b c : Q) :
    (A (g a) (g b))⁻¹ (g c) = g ((A a b)⁻¹ c) := by
  rw [← L.leftInner_conj_by_aut hg, mul_inv_rev, mul_inv_rev, _root_.inv_inv,
    Perm.mul_apply, Perm.mul_apply, Perm.inv_def g, Equiv.symm_apply_apply]

open Ternary

/-- The extension is equivariant under every automorphism of the original loop. -/
theorem exists_ternary_laws [Finite Q] [Nontrivial Q] (hs : L.Simple) :
    letI := L.diamondAddGroup ha ht
    ∃ D : Q → Q → AddMonoid.End Q, Laws M D ∧
      ∀ g : Perm Q, L.IsAut g → ∀ a b c, D (g a) (g b) (g c) = g (D a b c) := by
  let := L.diamondAddGroup ha ht
  let Θ (x : Q) : AddMonoid.End Q := AddMonoidHom.mk'
    (fun y => x ⋆ (x ⋆ y)) (L.square_linear ha ht x)
  let F (a b : Q) : AddMonoid.End Q :=
    AddMonoidHom.mk' (fun x => (A a b)⁻¹ x + x) (by
      intro x y
      have h : (A a b)⁻¹ (x + y) = (A a b)⁻¹ x + (A a b)⁻¹ y :=
        L.map_diamond (L.inverse_leftInner_aut ha a b) x y
      rw [h]
      abel)
  have hF (a b x : Q) : F a b x = (A a b)⁻¹ x + x := rfl
  have two : ∀ x : Q, x + x = 0 := L.diamond_square ha ht
  have span := L.involutivePoints_span ha ht hs
  have h0 : Θ 0 = 1 := AddMonoid.End.ext _ fun x => by
    change L.e ⋆ (L.e ⋆ x) = x
    rw [L.one_mul, L.one_mul]
  have htM (x : Q) : Θ x = 1 ↔ x ∈ M :=
    ⟨fun h => Equiv.ext fun y => congrArg (fun f : AddMonoid.End Q => f y) h,
     fun h => AddMonoid.End.ext _ fun y => Equiv.congr_fun h y⟩
  have hG (a) (h : a ∈ M) (b) (k : b ∈ M) (x) (j : x ∈ M) :
      F a b x = (Θ (a + x) + 1) b :=
    L.inverse_leftInner_difference ha ht h k j
  obtain ⟨D, hD, hd, hv⟩ := exists_trilinear two span F (fun a x => Θ (a + x) + 1) hG
    (fun x y => by rw [add_comm x y])
  have hd' (a) (h : a ∈ M) (b) (k : b ∈ M) (x) :
      D a b x = (A a b)⁻¹ x + x := by rw [hd a h b k, hF]
  have hv' (a) (h : a ∈ M) (x) (j : x ∈ M) (b) :
      D a b x = Θ (a + x) b + b := hv a h x j b
  have he (a) (h : a ∈ M) (b) (k : b ∈ M) (x) :
      x + D a b x = (A a b)⁻¹ x := by
    rw [hd' a h b k, add_comm x, add_assoc, two, add_zero]
  have hm (g : Perm Q) (hg : L.IsAut g) (a b c : Q) :
      D (g a) (g b) (g c) = g (D a b c) := by
    refine hD.map span (g := g) (L.map_diamond hg) ?_ a b c
    intro u hu v hw z
    have hg' : ∀ a b, g (a + b) = g a + g b := L.map_diamond hg
    rw [hd' _ (L.involutivePoints_aut hg hu) _ (L.involutivePoints_aut hg hw),
      hd' _ hu _ hw, hg', L.inverse_leftInner_map hg]
  refine ⟨D, hD.laws two span Θ htM hv' ?_ ?_ ?_ h0 ?_ ?_, hm⟩
  · intro a h
    have hA : A a a = 1 := by
      rw [leftInner, ht, L.left_e, inv_one, _root_.one_mul]
      exact h
    exact AddMonoid.End.ext _ fun x => by
      rw [hd' a h a h, hA, inv_one, Perm.one_apply, two]
      rfl
  · intro a h b k c j x l
    have hfix : (A a b)⁻¹ (Θ (c + x) a) = Θ (c + x) a :=
      Perm.inv_eq_iff_eq.mpr (L.leftInner_fixes_square_image ha ht h (c + x) b).symm
    have hfix' : (A a b)⁻¹ a = a :=
      Perm.inv_eq_iff_eq.mpr (L.leftInner_fixes ha a b).symm
    have hf : ∀ a' b', (A a b)⁻¹ (a' + b') = (A a b)⁻¹ a' + (A a b)⁻¹ b' :=
      L.map_diamond (L.inverse_leftInner_aut ha a b)
    rw [hd' a h b k, hv' c j x l, hf, hfix, hfix', two]
  · intro a h b k
    apply AddMonoid.End.ext
    intro x
    change (T (a ◇ b) * T (a ◇ b)) x = _
    rw [L.square_diamond_eq ha ht h k, Perm.mul_apply]
    change _ = (1 + D a b) ((1 + D b a) x)
    rw [end_add, end_add]
    exact ((he _ h _ k _).trans (congrArg (fun z => (A a b)⁻¹ z) (he _ k _ h x))).symm
  · intro a h b k x y z
    rw [he a h b k, he a h b k, he a h b k, he a h b k]
    exact hm _ (L.inverse_leftInner_aut ha a b) x y z
  · intro a h b k x j
    rw [he a h b k]
    exact L.involutivePoints_aut (L.inverse_leftInner_aut ha a b) j

/-- A common zero of the symmetrized operators forces all translations
to be involutory, and the two loop products coincide. -/
theorem associative_of_ternary_common (hs : L.Simple) :
    letI := L.diamondAddGroup ha ht
    ∀ D : Q → Q → AddMonoid.End Q, Laws M D →
      (∀ g : Perm Q, L.IsAut g → ∀ a b c, D (g a) (g b) (g c) = g (D a b c)) →
      (∃ x : Q, x ≠ 0 ∧ ∀ a b : Q, D a b x + D b a x = 0) → L.Associative := by
  let := L.diamondAddGroup ha ht
  intro D hD hmap hx
  let W := {x : Q | ∀ a b, D a b x + D b a x = 0}
  have hw : L.e ∈ W := by
    change ∀ a b, D a b 0 + D b a 0 = 0
    simp
  have hadd (x) (h : x ∈ W) (y) (k : y ∈ W) : x ◇ y ∈ W := by
    intro a b
    change D a b (x + y) + D b a (x + y) = 0
    rw [map_add, map_add, add_add_add_comm, h a b, k a b, add_zero]
  have hi (g : Perm Q) (hg : g ∈ L.mlt) (he : g L.e = L.e) (x) (h : x ∈ W) : g x ∈ W := by
    intro a b
    obtain ⟨u, rfl⟩ := g.surjective a
    obtain ⟨v, rfl⟩ := g.surjective b
    have hu := ha g hg he
    have hadd' : ∀ a b, g (a + b) = g a + g b := L.map_diamond hu
    rw [hmap g hu, hmap g hu, ← hadd', h u v]
    exact he
  have hz : ∀ x, x ∈ W := by
    rcases L.diamond_irreducible ha ht hs W hw hadd hi with h | h
    · obtain ⟨x, hx, hy⟩ := hx
      exact (hx (h x hy)).elim
    · exact h
  have hm (x : Q) : x ∈ M := by
    refine span_induct hD.two hD.span (P := fun y => y ∈ M) (fun _ h => h) ?_ ?_ x
    · change T L.e * T L.e = 1
      rw [L.left_e, _root_.one_mul]
    · intro a b h k
      exact hD.add_mem a h b k (AddMonoid.End.ext _ fun y => hz y a b)
  have hm' (x y : Q) : x ⋆ y = x ◇ y := L.mul_involutivePoints ha ht (hm x) (hm y)
  intro x y z
  simp only [hm', L.diamond_assoc ha ht]

end Palomar.Loop
