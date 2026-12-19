import ValidPatternData
import Mathlib.Logic.Equiv.Defs

namespace Thrackle

/-- A relabeling of the valid edges. Independence is needed only for pairs
of valid edges. The target pattern extends arbitrary invalid indices by
the default order on labels. -/
structure BoundedPatternReorientation (G H : Inst) where
  edge : Nat ≃ Nat
  reversed : Nat → Bool
  valid : ∀ e, edge e < H.m ↔ e < G.m
  independent : ∀ e f, e < G.m → f < G.m → H.indep (edge e) (edge f) = G.indep e f

namespace BoundedPatternReorientation

variable {G H : Inst} (R : BoundedPatternReorientation G H)

private def direction (e : Nat) : Int := if R.reversed e then -1 else 1

private def sign (P : Pattern G) (e f : Nat) : Int :=
  let a := R.edge.symm e
  let b := R.edge.symm f
  R.direction a * R.direction b * P.sgn a b

private def order (P : Pattern G) (e f g : Nat) : Bool :=
  let a := R.edge.symm e
  let b := R.edge.symm f
  let c := R.edge.symm g
  if R.reversed a then P.lt a c b else P.lt a b c

private def validPattern (P : Pattern G) : ValidPatternData H where
  sgn := R.sign P
  lt := R.order P
  sgn_val := by
    intro e f ve vf indep
    obtain ⟨e, rfl⟩ := R.edge.surjective e
    obtain ⟨f, rfl⟩ := R.edge.surjective f
    have ve := (R.valid e).mp ve
    have vf := (R.valid f).mp vf
    rw [R.independent e f ve vf] at indep
    rcases P.sgn_val e f indep with s | s <;>
      cases re : R.reversed e <;> cases rf : R.reversed f <;>
      simp [sign, direction, re, rf, s]
  sgn_anti := by
    intro e f ve vf indep
    obtain ⟨e, rfl⟩ := R.edge.surjective e
    obtain ⟨f, rfl⟩ := R.edge.surjective f
    rw [R.independent e f ((R.valid e).mp ve) ((R.valid f).mp vf)] at indep
    simp only [sign, Equiv.symm_apply_apply, P.sgn_anti e f indep, Int.mul_neg, Int.neg_inj]
    rw [Int.mul_comm (R.direction f) (R.direction e)]
  lt_trans := by
    intro e f g h ve vf vg vh ef eg eh fg gh
    obtain ⟨e, rfl⟩ := R.edge.surjective e
    obtain ⟨f, rfl⟩ := R.edge.surjective f
    obtain ⟨g, rfl⟩ := R.edge.surjective g
    obtain ⟨h, rfl⟩ := R.edge.surjective h
    rw [R.independent e f ((R.valid e).mp ve) ((R.valid f).mp vf)] at ef
    rw [R.independent e g ((R.valid e).mp ve) ((R.valid g).mp vg)] at eg
    rw [R.independent e h ((R.valid e).mp ve) ((R.valid h).mp vh)] at eh
    cases r : R.reversed e
    · simp [order, r] at fg gh ⊢
      exact P.lt_trans e f g h ef eg eh fg gh
    · simp [order, r] at fg gh ⊢
      exact P.lt_trans e h g f eh eg ef gh fg
  lt_total := by
    intro e f g ve vf vg ef eg ne
    obtain ⟨e, rfl⟩ := R.edge.surjective e
    obtain ⟨f, rfl⟩ := R.edge.surjective f
    obtain ⟨g, rfl⟩ := R.edge.surjective g
    rw [R.independent e f ((R.valid e).mp ve) ((R.valid f).mp vf)] at ef
    rw [R.independent e g ((R.valid e).mp ve) ((R.valid g).mp vg)] at eg
    have h : f ≠ g := fun eq => ne (congrArg R.edge eq)
    cases r : R.reversed e
    · simpa [order, r] using P.lt_total e f g ef eg h
    · simpa [order, r] using P.lt_total e g f eg ef h.symm
  lt_asymm := by
    intro e f g ve vf vg ef eg fg
    obtain ⟨e, rfl⟩ := R.edge.surjective e
    obtain ⟨f, rfl⟩ := R.edge.surjective f
    obtain ⟨g, rfl⟩ := R.edge.surjective g
    rw [R.independent e f ((R.valid e).mp ve) ((R.valid f).mp vf)] at ef
    rw [R.independent e g ((R.valid e).mp ve) ((R.valid g).mp vg)] at eg
    cases r : R.reversed e
    · simp [order, r] at fg ⊢
      exact P.lt_asymm e f g ef eg fg
    · simp [order, r] at fg ⊢
      exact P.lt_asymm e g f eg ef fg

def pattern (P : Pattern G) : Pattern H := (R.validPattern P).extend

theorem sign_map (P : Pattern G) (e f : Nat) (ve : e < G.m) (vf : f < G.m) :
    (R.pattern P).sgn (R.edge e) (R.edge f) =
      (if R.reversed e then (-1 : Int) else 1) * (if R.reversed f then -1 else 1) * P.sgn e f := by
  rw [pattern, ValidPatternData.sign_extend _ _ _ ((R.valid e).mpr ve) ((R.valid f).mpr vf)]
  simp [validPattern, sign, direction]

theorem order_map (P : Pattern G) (e f g : Nat) (ve : e < G.m) (vf : f < G.m) (vg : g < G.m) :
    (R.pattern P).lt (R.edge e) (R.edge f) (R.edge g) =
      if R.reversed e then P.lt e g f else P.lt e f g := by
  rw [pattern, ValidPatternData.order_extend _ _ _ _ ((R.valid e).mpr ve) ((R.valid f).mpr vf) ((R.valid g).mpr vg)]
  simp [validPattern, order]

end BoundedPatternReorientation

end Thrackle
