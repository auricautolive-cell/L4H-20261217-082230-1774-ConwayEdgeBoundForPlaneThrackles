import ThrackleFormula.Spec
import Mathlib.Logic.Equiv.Defs

namespace Thrackle

/-- A bijection of labels preserving incidences, with an optional direction
change on each edge. Endpoints are compared for every index because
`Pattern` specifies signs and orders on unbounded natural-number labels. -/
structure PatternReorientation (G H : Inst) where
  vertex : Nat ≃ Nat
  edge : Nat ≃ Nat
  reversed : Nat → Bool
  tail : ∀ e, H.tail (edge e) = vertex (if reversed e then G.head e else G.tail e)
  head : ∀ e, H.head (edge e) = vertex (if reversed e then G.tail e else G.head e)
  nonloop : ∀ e, reversed e = true → G.tail e ≠ G.head e

namespace PatternReorientation

variable {G H : Inst} (R : PatternReorientation G H)

theorem isAt (e z : Nat) : H.isAt (R.edge e) (R.vertex z) = G.isAt e z := by
  have eq (x : Nat) : (R.vertex x == R.vertex z) = (x == z) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact R.vertex.injective.eq_iff
  cases h : R.reversed e <;>
    simp [Inst.isAt, R.tail, R.head, h, eq, Bool.or_comm]

theorem indep (e f : Nat) : H.indep (R.edge e) (R.edge f) = G.indep e f := by
  change (R.edge e != R.edge f && !(H.isAt (R.edge f) (H.tail (R.edge e))) &&
    !(H.isAt (R.edge f) (H.head (R.edge e)))) = _
  cases h : R.reversed e <;>
    simp only [R.tail, R.head, h, Bool.false_eq_true, ite_false, ite_true, R.isAt]
  all_goals
    unfold Inst.indep
    have eEq : (R.edge e == R.edge f) = (e == f) := by
      apply Bool.eq_iff_iff.mpr
      simp [beq_iff_eq]
    simp only [bne, eEq]
  rw [Bool.and_assoc, Bool.and_assoc, Bool.and_comm (!(G.isAt f (G.head e)))]

theorem touches (r e : Nat) : H.touches (R.edge r) (R.edge e) = G.touches r e := by
  have eq (J : Inst) (r e : Nat) :
      J.touches r e = (J.isAt r (J.tail e) || J.isAt r (J.head e)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Inst.touches, Inst.isAt, Bool.or_eq_true, beq_iff_eq, or_assoc]
    simp only [eq_comm (a := J.tail e), eq_comm (a := J.head e)]
  rw [eq, eq]
  cases h : R.reversed e <;>
    simp [R.tail, R.head, h, R.isAt, Bool.or_comm]

def orientationSign (R : PatternReorientation G H) (e : Nat) : Int :=
  if R.reversed e then -1 else 1

private def signAt (R : PatternReorientation G H) (P : Pattern G) (e f : Nat) : Int :=
  let a := R.edge.symm e
  let b := R.edge.symm f
  R.orientationSign a * R.orientationSign b * P.sgn a b

private def orderAt (R : PatternReorientation G H) (P : Pattern G) (e f g : Nat) : Bool :=
  let a := R.edge.symm e
  let b := R.edge.symm f
  let c := R.edge.symm g
  if R.reversed a then P.lt a c b else P.lt a b c

protected def pattern (P : Pattern G) : Pattern H where
  sgn := R.signAt P
  lt := R.orderAt P
  sgn_val := by
    intro e f h
    obtain ⟨e, rfl⟩ := R.edge.surjective e
    obtain ⟨f, rfl⟩ := R.edge.surjective f
    rw [R.indep] at h
    rcases P.sgn_val e f h with sign | sign <;>
      cases re : R.reversed e <;> cases rf : R.reversed f <;>
      simp [signAt, orientationSign, sign, re, rf]
  sgn_anti := by
    intro e f h
    obtain ⟨e, rfl⟩ := R.edge.surjective e
    obtain ⟨f, rfl⟩ := R.edge.surjective f
    rw [R.indep] at h
    simp only [signAt, Equiv.symm_apply_apply, P.sgn_anti e f h, Int.mul_neg, Int.neg_inj]
    rw [Int.mul_comm (R.orientationSign f) (R.orientationSign e)]
  lt_trans := by
    intro e f g h ef eg eh fg gh
    obtain ⟨e, rfl⟩ := R.edge.surjective e
    obtain ⟨f, rfl⟩ := R.edge.surjective f
    obtain ⟨g, rfl⟩ := R.edge.surjective g
    obtain ⟨h, rfl⟩ := R.edge.surjective h
    simp only [R.indep] at ef eg eh
    cases re : R.reversed e
    · simp [orderAt, re] at fg gh ⊢
      exact P.lt_trans e f g h ef eg eh fg gh
    · simp [orderAt, re] at fg gh ⊢
      exact P.lt_trans e h g f eh eg ef gh fg
  lt_total := by
    intro e f g ef eg fg
    obtain ⟨e, rfl⟩ := R.edge.surjective e
    obtain ⟨f, rfl⟩ := R.edge.surjective f
    obtain ⟨g, rfl⟩ := R.edge.surjective g
    simp only [R.indep] at ef eg
    have different : f ≠ g := fun same => fg (congrArg R.edge same)
    cases re : R.reversed e
    · simpa [orderAt, re] using P.lt_total e f g ef eg different
    · simpa [orderAt, re] using P.lt_total e g f eg ef different.symm
  lt_asymm := by
    intro e f g ef eg fg
    obtain ⟨e, rfl⟩ := R.edge.surjective e
    obtain ⟨f, rfl⟩ := R.edge.surjective f
    obtain ⟨g, rfl⟩ := R.edge.surjective g
    simp only [R.indep] at ef eg
    cases re : R.reversed e
    · simp [orderAt, re] at fg ⊢
      exact P.lt_asymm e f g ef eg fg
    · simp [orderAt, re] at fg ⊢
      exact P.lt_asymm e g f eg ef fg

@[simp] theorem pattern_sign (P : Pattern G) (e f : Nat) :
    (R.pattern P).sgn (R.edge e) (R.edge f) =
      R.orientationSign e * R.orientationSign f * P.sgn e f := by
  simp [PatternReorientation.pattern, signAt]

@[simp] theorem pattern_order (P : Pattern G) (e f g : Nat) :
    (R.pattern P).lt (R.edge e) (R.edge f) (R.edge g) =
      if R.reversed e then P.lt e g f else P.lt e f g := by
  simp [PatternReorientation.pattern, orderAt]

end PatternReorientation

end Thrackle
