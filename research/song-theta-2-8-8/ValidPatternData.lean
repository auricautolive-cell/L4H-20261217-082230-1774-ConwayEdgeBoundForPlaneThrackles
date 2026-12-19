import ThrackleFormula.Spec

namespace Thrackle

/-- Signs and orders on the actual edges of an instance. Every occurrence
in the geometric encoding is a bounded edge label. -/
structure ValidPatternData (G : Inst) where
  sgn : Nat → Nat → Int
  lt : Nat → Nat → Nat → Bool
  sgn_val : ∀ e f, e < G.m → f < G.m → G.indep e f = true → sgn e f = 1 ∨ sgn e f = -1
  sgn_anti : ∀ e f, e < G.m → f < G.m → G.indep e f = true → sgn f e = -sgn e f
  lt_trans : ∀ e f g h, e < G.m → f < G.m → g < G.m → h < G.m →
    G.indep e f = true → G.indep e g = true → G.indep e h = true →
    lt e f g = true → lt e g h = true → lt e f h = true
  lt_total : ∀ e f g, e < G.m → f < G.m → g < G.m →
    G.indep e f = true → G.indep e g = true → f ≠ g → lt e f g = true ∨ lt e g f = true
  lt_asymm : ∀ e f g, e < G.m → f < G.m → g < G.m →
    G.indep e f = true → G.indep e g = true → lt e f g = true → lt e g f = false

namespace ValidPatternData

variable {G : Inst} (V : ValidPatternData G)

private def sign (e f : Nat) : Int :=
  if e < G.m ∧ f < G.m then V.sgn e f else if e < f then 1 else -1

private def order (e f g : Nat) : Bool :=
  if e < G.m ∧ f < G.m ∧ g < G.m then V.lt e f g else decide (f < g)

/-- Complete a pattern by placing every invalid label after all valid
labels, ordered by its index. The extra signs and orders carry no geometric
information. -/
def extend (V : ValidPatternData G) : Pattern G where
  sgn := V.sign
  lt := V.order
  sgn_val := by
    intro e f ef
    by_cases he : e < G.m <;> by_cases hf : f < G.m
    · simpa [sign, he, hf] using V.sgn_val e f he hf ef
    all_goals
      by_cases h : e < f <;> simp [sign, he, hf, h]
  sgn_anti := by
    intro e f ef
    have distinct : e ≠ f := by
      intro eq
      subst f
      simp [Inst.indep] at ef
    by_cases he : e < G.m <;> by_cases hf : f < G.m
    · simpa [sign, he, hf] using V.sgn_anti e f he hf ef
    all_goals
      rcases Nat.lt_or_gt_of_ne distinct with h | h
      · have reverse : ¬ f < e := by omega
        simp [sign, he, hf, h, reverse]
      · have reverse : ¬ e < f := by omega
        simp [sign, he, hf, h, reverse]
  lt_trans := by
    intro e f g h ef eg eh fg gh
    by_cases ve : e < G.m <;> by_cases vf : f < G.m <;> by_cases vg : g < G.m <;> by_cases vh : h < G.m
    all_goals
      simp [order, ve, vf, vg, vh] at fg gh ⊢
    all_goals
      first | exact V.lt_trans e f g h ve vf vg vh ef eg eh fg gh | omega
  lt_total := by
    intro e f g ef eg fg
    by_cases ve : e < G.m <;> by_cases vf : f < G.m <;> by_cases vg : g < G.m
    all_goals
      simp [order, ve, vf, vg]
    all_goals
      first | exact V.lt_total e f g ve vf vg ef eg fg | omega
  lt_asymm := by
    intro e f g ef eg fg
    by_cases ve : e < G.m <;> by_cases vf : f < G.m <;> by_cases vg : g < G.m
    all_goals
      simp [order, ve, vf, vg] at fg ⊢
    all_goals
      first | exact V.lt_asymm e f g ve vf vg ef eg fg | omega

theorem sign_extend (e f : Nat) (ve : e < G.m) (vf : f < G.m) :
    V.extend.sgn e f = V.sgn e f := by
  simp [extend, sign, ve, vf]

theorem order_extend (e f g : Nat) (ve : e < G.m) (vf : f < G.m) (vg : g < G.m) :
    V.extend.lt e f g = V.lt e f g := by
  simp [extend, order, ve, vf, vg]

end ValidPatternData

end Thrackle
