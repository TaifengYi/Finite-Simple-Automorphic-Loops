module

public import Palomar.InnerRadical
public import Palomar.InnerPower
public import Palomar.InnerComponent

/-!
# Uniqueness of the minimal normal subgroup of the inner mapping group

In a hypothetical noncommutative counterexample of even order, the inner
mapping group has a unique minimal normal subgroup. This proof uses only
elementary finite group arguments and the inversion labels.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv Subgroup
open scoped commutatorElement

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic) (hs : L.Simple)
    (hj : L.inversion ha ≠ 1)

include hs hj in
theorem coreStep_injective : Function.Injective (L.coreStep ha) := by
  intro x y h
  exact L.label_injective ha hs hj (mul_right_cancel h)

theorem coreStep_left (x y : Q) :
    L.coreStep ha (L.mul x y) = (L.left x * L.coreStep ha y * (L.left x)⁻¹) *
      L.coreStep ha x := by
  have h := L.label_equivariant ha (L.left_mem x) y
  rw [left_apply] at h
  unfold coreStep
  rw [h]
  conv_rhs => arg 2; arg 1; unfold label
  simp only [mul_assoc, inv_mul_cancel_left, inversion_mul_self,
    _root_.one_mul, ← mul_assoc (L.inversion ha) (L.inversion ha)]

variable {a : Q} (hf : L.inv a = a)

/-- The label product of a loop involution, regarded as an inner mapping. -/
noncomputable def innerStep : L.inn := ⟨L.coreStep ha a, L.coreStep_mem_inn ha hf⟩

theorem innerStep_sq : L.innerStep ha hf * L.innerStep ha hf = 1 :=
  Subtype.ext (L.coreStep_mul_self ha hf)

include hs hj

theorem commute_core_iff (c : L.inn) (x : Q) :
    Commute (L.coreStep ha x) c.val ↔ c.val x = x := by
  constructor
  · intro hc
    apply L.coreStep_injective ha hs hj
    exact (L.coreStep_equivariant ha c.property _).trans hc.symm.mul_inv_cancel
  · intro hx
    have h := L.coreStep_equivariant ha c.property x
    rw [hx] at h
    exact (show Commute c.val (L.coreStep ha x) from mul_inv_eq_iff_eq_mul.mp h.symm).symm

theorem commute_innerStep_iff (c : L.inn) :
    Commute (L.innerStep ha hf) c ↔ c.val a = a := by
  rw [← L.commute_core_iff ha hs hj]
  exact ⟨fun hh => hh.map L.inn.subtype, fun hh => Subtype.ext hh.eq⟩

theorem commute_left_of_innerStep (c : L.inn) (hc : Commute (L.innerStep ha hf) c) :
    Commute c.val (L.left a) :=
  (L.commute_translations (ha c.val (L.inn_le_mlt c.property) (L.inn_fix c.property))
    ((L.commute_innerStep_iff ha hs hj hf c).mp hc)).1

omit hs hj in
theorem step_pair_eq (n : L.inn) : L.left a * L.inn.subtype ⁅n, L.innerStep ha hf⁆ *
    (L.left a)⁻¹ = L.coreStep ha (L.mul a (n.val a)) := by
  let t := L.coreStep ha a
  have ht : Commute t (L.left a) := by
    have h : L.label ha a a = a := by
      have he : (L.left a)⁻¹ a = L.e := Perm.inv_eq_iff_eq.mpr (L.mul_one a).symm
      rw [label, Perm.mul_apply, he, Perm.mul_apply, inversion_apply, L.inv_e, left_apply, L.mul_one]
    have he : t a = a := by change L.label ha a (L.inv a) = a; rw [hf, h]
    have hm : t ∈ L.inn := L.coreStep_mem_inn ha hf
    exact (L.commute_translations (ha t (L.inn_le_mlt hm) (L.inn_fix hm)) he).1
  rw [L.coreStep_left ha, L.coreStep_equivariant ha n.property a]
  change L.left a * (n.val * t * n.val⁻¹ * t⁻¹) * (L.left a)⁻¹ = _
  rw [← conj_mul, ht.symm.inv_right.mul_inv_cancel,
    ← mul_eq_one_iff_eq_inv.mp (show t * t = 1 from L.coreStep_mul_self ha hf)]

omit hs hj in
theorem normalizes_inn_map {N : Subgroup L.inn} (hn : N.Normal) :
    L.inn ≤ normalizer (N.map L.inn.subtype : Set (Perm Q)) := by
  apply (normal_subgroupOf_iff_le_normalizer (Subgroup.map_subtype_le N)).mp
  change ((N.map L.inn.subtype).comap L.inn.subtype).Normal
  rwa [comap_map_eq_self_of_injective L.inn.subtype_injective]

include ha in
omit hj in
theorem inn_normal_fixed' {N : Subgroup L.inn} (hn : N.Normal) (hne : N ≠ ⊥)
    {x : Q} (hx : ∀ n ∈ N, (n : L.inn).val x = x) : x = L.e := by
  refine L.inn_normal_fixed ha hs (map_subtype_le N) ?_ (L.normalizes_inn_map hn) ?_
  · exact fun he => hne ((map_eq_bot_iff_of_injective _ L.inn.subtype_injective).mp he)
  · rintro _ ⟨n,h,rfl⟩
    exact hx n h

include ha in
omit hj in
theorem inn_of_commutator_central {N : Subgroup L.inn} (hn : N.Normal) (hne : N ≠ ⊥)
    {w : Perm Q} (hw : w ∈ L.mlt)
    (hc : ∀ m n : N, Commute m.val.val ⁅n.val.val, w⁆) : w ∈ L.inn := by
  refine L.mem_inn.mpr ⟨hw, ?_⟩
  suffices w⁻¹ L.e = L.e from (Perm.inv_eq_iff_eq.mp this).symm
  apply L.inn_normal_fixed' ha hs hn hne
  intro n h
  have he : ⁅n.val,w⁆ ∈ L.inn := by
    refine L.inn_normalizer hs (map_subtype_le N) ?_ (L.normalizes_inn_map hn) ?_
    · exact fun he => hne ((map_eq_bot_iff_of_injective _ L.inn.subtype_injective).mp he)
    · have hm := L.inn_le_mlt n.property
      refine ⟨?_, centralizer_le_normalizer _ (mem_centralizer_iff.mpr ?_)⟩
      · rw [commutatorElement_def]
        exact L.mlt.mul_mem (L.mlt.mul_mem (L.mlt.mul_mem hm hw) (L.mlt.inv_mem hm))
          (L.mlt.inv_mem hw)
      · rintro _ ⟨m,h',rfl⟩
        exact (hc ⟨m,h'⟩ ⟨n,h⟩).eq
  have he' := L.inn_fix he
  rw [commutatorElement_def, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply] at he'
  have hh : n.val⁻¹ (w⁻¹ L.e) = w⁻¹ L.e :=
    Perm.eq_inv_iff_eq.mpr (n.val.injective (he'.trans (L.inn_fix n.property).symm))
  exact (Perm.inv_eq_iff_eq.mp hh).symm

variable {N M : Subgroup L.inn} (hn : N.Normal) (hm : M.Normal)
    (hme : M ≠ ⊥) (hNM : ∀ n ∈ N, ∀ m ∈ M, Commute n m)

include hn hm hme hNM

/-- If another nontrivial normal subgroup commutes with `N`, no nonidentity
difference from `t` coming from `N` can be an involution. -/
theorem inner_difference_noninvol (n : L.inn) (h : n ∈ N)
    (he : ⁅n, L.innerStep ha hf⁆ * ⁅n, L.innerStep ha hf⁆ = 1) :
    ⁅n, L.innerStep ha hf⁆ = 1 := by
  let t := L.innerStep ha hf
  let v := ⁅n,t⁆
  have hc : Commute t v := by
    apply mul_inv_eq_iff_eq_mul.mp
    exact (Difference.inverted (L.innerStep_sq ha hf) n).trans (mul_eq_one_iff_eq_inv.mp he).symm
  have hell : v.val = L.coreStep ha (L.mul a (n.val a)) := by
    exact (L.commute_left_of_innerStep ha hs hj hf v hc).symm.mul_inv_cancel.symm.trans
      (L.step_pair_eq ha hf n)
  have hv : v ∈ N := Difference.mem hn h t
  have hy : L.mul a (n.val a) = L.e := by
    apply L.inn_normal_fixed' ha hs hm hme
    intro m h'
    apply (L.commute_core_iff ha hs hj m _).mp
    rw [← hell]
    exact (hNM v hv m h').map L.inn.subtype
  rw [hy, L.coreStep_e] at hell
  exact Subtype.ext hell

theorem inner_difference_odd [Finite Q] {n : L.inn} (h : n ∈ N) :
    Odd (orderOf ⁅n, L.innerStep ha hf⁆) :=
  Difference.odd hn (L.innerStep_sq ha hf)
    (L.inner_difference_noninvol ha hs hj hf hn hm hme hNM) h

omit hn in
/-- No nontrivial normal subgroup can commute with a nonabelian minimal
normal subgroup of the inner mapping group in even degree. -/
theorem inner_minimal_centralizer [Finite Q] (heven : Even (Nat.card Q))
    (hN : MinimalNormal N) (hnc : ¬ IsMulCommutative N) : False := by
  obtain ⟨a, hf, hne⟩ := L.exists_fixed_inversion ha heven
  let t := L.innerStep ha hf
  let f := L.inn.subtype
  let p := L.left a
  have hn := hN.normal
  have hp : ∀ c, Commute t c → Commute (f c) p := L.commute_left_of_innerStep ha hs hj hf
  have hdiag (k : L.inn) : Commute (f ⁅k,t⁆) (p * f ⁅k,t⁆ * p⁻¹) :=
    (L.involution_step ha hf k.property).1
  apply hne
  apply L.inn_normal_fixed' ha hs hm hme
  intro m h'
  let u := ⁅m,t⁆
  let w := p * f u * p⁻¹
  have ht : t * t = 1 := L.innerStep_sq ha hf
  have hc (n : N) : Commute (f t) ⁅f n.val, w⁆ :=
    Difference.centralizes_mixed hn ht f p M hm hNM hp hdiag n.property
      (L.inner_difference_odd ha hs hj hf hn hm hme hNM n.property) h'
  have hw (n : N) (h : Commute (f t) (f n.val)) : Commute (f n.val) w := by
    have h₁ := hp n.val (Subtype.ext h.eq)
    have h₂ := (hNM _ n.property u (Difference.mem hm h' t)).map f
    exact (h₁.mul_right h₂).mul_right h₁.inv_right
  have hwm : w ∈ L.mlt := L.mlt.mul_mem
    (L.mlt.mul_mem (L.left_mem _) (L.inn_le_mlt u.property)) (L.mlt.inv_mem (L.left_mem _))
  have hwi : w ∈ L.inn := by
    apply L.inn_of_commutator_central ha hs hn hN.ne_bot hwm
    exact Component.commutator_central (f.comp N.subtype) (f t) w hc (hN.center_bot hnc)
      hN.normal_sup_centralizer (MulAut.conjNormal t) (fun _ => rfl) hw
  have huw : Commute t u := by
    have hfix := L.inn_fix hwi
    have hpa : p⁻¹ L.e = a := hf
    change p (u.val (p⁻¹ L.e)) = L.e at hfix
    rw [hpa] at hfix
    exact (L.commute_innerStep_iff ha hs hj hf u).mpr
      (p.injective (hfix.trans (Perm.inv_eq_iff_eq.mp hpa)))
  have hu : u * u = 1 := mul_eq_one_iff_eq_inv.mpr
    (huw.mul_inv_cancel.symm.trans (Difference.inverted ht m))
  have hz := L.inner_difference_noninvol ha hs hj hf hm hn hN.ne_bot
    (fun x hx y hy => (hNM y hy x hx).symm) m h' hu
  exact (L.commute_innerStep_iff ha hs hj hf m).mp
    (commutatorElement_eq_one_iff_commute.mp hz).symm

omit hn hm hme hNM hj
include ha

/-- The inner mapping group of any finite simple noncommutative automorphic
loop of even order has a unique minimal normal subgroup. -/
theorem inn_unique_minimal [Finite Q] (heven : Even (Nat.card Q)) (hnc : ¬L.Commutative) :
    ∃! N : Subgroup L.inn, MinimalNormal N := by
  have hj := L.inversion_ne_one ha hnc
  obtain ⟨a, hf, hne⟩ := L.exists_fixed_inversion ha heven
  have : Nontrivial L.inn := ⟨L.innerStep ha hf, 1, fun h =>
    L.coreStep_ne_one ha hs hj hne (congrArg Subtype.val h)⟩
  obtain ⟨S,hS⟩ := MinimalNormal.exists_minimal (G := L.inn)
  refine ⟨S, hS, fun M hM => ?_⟩
  by_contra he
  exact L.inner_minimal_centralizer ha hs hj hM.normal hM.ne_bot
    (fun n hn m hm => hS.commute hM (Ne.symm he) n m hn hm) heven hS
    (L.inn_normal_nonabelian ha hs heven hnc hS.normal hS.ne_bot)

end Palomar.Loop
