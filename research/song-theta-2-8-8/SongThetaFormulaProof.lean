import SongThetaLexProof

namespace Thrackle
namespace SongTheta

private theorem symmetry_bounds (g : Symmetry) :
    ∀ e < 18, g.edge e < 18 ∧ g.edge (g.edge e) = e := by
  cases g <;> decide +kernel

private theorem symmetry_independent (g : Symmetry) :
    ∀ e < 18, ∀ f < 18, graph.indep (g.edge e) (g.edge f) = graph.indep e f := by
  cases g <;> decide +kernel

private theorem swap_sign_eq (P : Diagram) (e f : Nat) :
    (swapPattern P).sgn (swapPathsEdge e) (swapPathsEdge f) = -P.sgn e f := by
  exact (swapReorientation.pattern_sign (reflection.pattern P) e f).trans (by simp [swapReorientation,
    PatternReorientation.orientationSign, PatternMirror.pattern])

private theorem swap_order_eq (P : Diagram) (e f g : Nat) :
    (swapPattern P).lt (swapPathsEdge e) (swapPathsEdge f) (swapPathsEdge g) = P.lt e f g :=
  swapReorientation.pattern_order (reflection.pattern P) e f g

private theorem sign_transport (g : Symmetry) (P : Diagram) (e f : Nat) (ve : e < 18) (vf : f < 18) :
    (g.pattern P).sgn (g.edge e) (g.edge f) = if g.mirrored then -P.sgn e f else P.sgn e f := by
  cases g
  · exact swap_sign_eq P e f
  · exact reversed_reflected_sign P e f ve vf
  · change (swapPattern (reversePattern P)).sgn
      (swapPathsEdge (reversePathsEdge e)) (swapPathsEdge (reversePathsEdge f)) = _
    rw [swap_sign_eq, reversed_reflected_sign P e f ve vf, Int.neg_neg]
    rfl

private theorem order_transport (g : Symmetry) (P : Diagram) (e f h : Nat)
    (ve : e < 18) (vf : f < 18) (vh : h < 18) :
    (g.pattern P).lt (g.edge e) (g.edge f) (g.edge h) =
      if g.reversed then P.lt e h f else P.lt e f h := by
  cases g
  · exact swap_order_eq P e f h
  · exact reversed_reflected_order P e f h ve vf vh
  · change (swapPattern (reversePattern P)).lt
      (swapPathsEdge (reversePathsEdge e)) (swapPathsEdge (reversePathsEdge f))
      (swapPathsEdge (reversePathsEdge h)) = _
    rw [swap_order_eq, reversed_reflected_order P e f h ve vf vh]
    rfl

private def supported (key : Var) : Bool :=
  match key with
  | .s e f => decide (e < 18 ∧ f < 18) && graph.indep e f
  | .o e f h => decide (e < 18 ∧ f < 18 ∧ h < 18 ∧ f ≠ h) && graph.indep e f && graph.indep e h
  | _ => false

private theorem supported_keys : atomKeys.all supported = true := by decide +kernel

private theorem signNode_ret (P : Diagram) (W : Nat → Nat → Nat → Nat → Colouring) (e f : Nat)
    (h : graph.indep e f = true) :
    Ret (signNode e f) (fun n => n.eval (assign P W) = decide (P.sgn e f = 1)) := by
  unfold signNode
  split
  · exact mkVar_ret (assign P W) _
  · refine Ret.bind (mkVar_ret (assign P W) _) (fun n hn => ?_)
    refine (mkNot_ret (assign P W) n).mono (fun _ hv => ?_)
    rw [hv, hn, assign_s, P.sgn_anti e f h]
    rcases P.sgn_val e f h with h | h <;> simp [h]

private theorem imageNode_ret (g : Symmetry) (P : Diagram) (W : Nat → Nat → Nat → Nat → Colouring)
    (key : Var) (ok : supported key = true) :
    Ret (imageNode g key) (fun n => n.eval (assign P W) = assign (g.pattern P) W key) := by
  cases key with
  | s e f =>
    simp only [supported, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨ve, vf⟩, independent⟩ := ok
    have he := symmetry_bounds g e ve
    have hf := symmetry_bounds g f vf
    have crossing := (symmetry_independent g e ve f vf).trans independent
    have action := sign_transport g P (g.edge e) (g.edge f) he.1 hf.1
    rw [he.2, hf.2] at action
    unfold imageNode
    refine Ret.bind (signNode_ret P W (g.edge e) (g.edge f) crossing) (fun a ha => ?_)
    split
    · rename_i mirror
      refine (mkNot_ret (assign P W) a).mono (fun _ hn => ?_)
      rw [hn, ha, assign_s, action, ite_eq_left mirror]
      rcases P.sgn_val _ _ crossing with h | h <;> simp [h]
    · rename_i same
      apply Ret.pure
      rw [ha, assign_s, action, ite_eq_right same]
  | o e f h =>
    simp only [supported, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨ve, vf, vh, distinct⟩, ef⟩, eh⟩ := ok
    have de := symmetry_bounds g e ve
    have df := symmetry_bounds g f vf
    have dh := symmetry_bounds g h vh
    have ef' := (symmetry_independent g e ve f vf).trans ef
    have eh' := (symmetry_independent g e ve h vh).trans eh
    have distinct' : g.edge f ≠ g.edge h := fun eq =>
      distinct (by simpa only [df.2, dh.2] using congrArg g.edge eq)
    have action := order_transport g P (g.edge e) (g.edge f) (g.edge h) de.1 df.1 dh.1
    rw [de.2, df.2, dh.2] at action
    unfold imageNode
    refine Ret.bind (before_ret P W (g.edge e) (g.edge f) (g.edge h) ef' eh' distinct') (fun a ha => ?_)
    split
    · rename_i rev
      refine (mkNot_ret (assign P W) a).mono (fun _ hn => ?_)
      rw [hn, ha, assign_o, action, ite_eq_left rev]
      exact P.not_lt _ _ _ ef' eh' distinct'
    · rename_i same
      apply Ret.pure
      rw [ha, assign_o, action, ite_eq_right same]
  | st | cv | cx => simp [supported] at ok

private theorem map_evaluation {σ : Var → Bool} {f : Var → Bool} {l : List Var} {ns : List Node}
    (h : All2 (fun key node => node.eval σ = f key) l ns) :
    ns.map (Node.eval σ) = l.map f := by
  induction h with
  | nil => rfl
  | cons heq _ ih => simp [heq, ih]

private theorem read_word (P : Diagram) (W : Nat → Nat → Nat → Nat → Colouring) :
    atomKeys.map (assign P W) = word P := by
  simp only [atomKeys, word, List.map_append, List.map_map]
  rfl

private theorem addSymmetry_ret (P : Diagram) (W : Nat → Nat → Nat → Nat → Colouring)
    (g : Symmetry) (left : List Node) (base : left.map (Node.eval (assign P W)) = word P)
    (lex : word P ≤ word (g.pattern P)) :
    Ret (addSymmetry left g) (fun n => n.eval (assign P W) = true) := by
  unfold addSymmetry
  refine Ret.bind (Ret.mapM (Q := fun key node => node.eval (assign P W) = assign (g.pattern P) W key)
    (fun key member => imageNode_ret g P W key (List.all_eq_true.mp supported_keys key member))) (fun right hr => ?_)
  have image := (map_evaluation hr).trans (read_word (g.pattern P) W)
  have hlen : left.length = right.length := by
    have l := congrArg List.length base
    have r := congrArg List.length image
    simp only [List.length_map] at l r
    have equal : (word P).length = (word (g.pattern P)).length := by simp [word]
    exact l.trans (equal.trans r.symm)
  exact (lexConstraint_ret (assign P W) left right hlen).mono
    (fun _ hn => hn.mpr (by rwa [base, image]))

private theorem constrained_ret (P : Diagram) (holds : Satisfies P)
    (lex : ∀ g : Symmetry, word P ≤ word (g.pattern P)) :
    Ret constrainedStatements (fun stmts => ∀ n ∈ stmts, n.eval (assign P (colours P)) = true) := by
  unfold constrainedStatements
  refine Ret.bind (statements_ret P holds) (fun base hb => ?_)
  let W := colours P
  refine Ret.bind (Ret.mapM (Q := fun key n => n.eval (assign P W) = assign P W key)
    (fun key _ => mkVar_ret (assign P W) key)) (fun originals hlo => ?_)
  have wordOriginal := (map_evaluation hlo).trans (read_word P W)
  refine Ret.bind (Ret.mapM (Q := fun _ node => node.eval (assign P W) = true)
    (fun g _ => addSymmetry_ret P W g originals wordOriginal (lex g))) (fun constraints hconstraints => ?_)
  refine Ret.pure (fun n member => ?_)
  rw [List.mem_append] at member
  rcases member with h | h
  · exact hb n h
  · obtain ⟨_, _, heval⟩ := hconstraints.mem_right n h
    exact heval

theorem constrained_sat (P : Diagram) (holds : Satisfies P) :
    ∃ assignment : Nat → Bool, Cnf.Sat assignment constrainedCnf := by
  obtain ⟨Q, hQ, a, b, c⟩ := exists_lex_pattern P holds
  have inequalities (g : Symmetry) : word Q ≤ word (g.pattern Q) := by
    cases g
    · exact a
    · exact b
    · exact c
  exact ⟨_, Cnf.ofStatements_sat (assign Q (colours Q)) _
    (constrained_ret Q hQ inequalities Table.initial)⟩

#print axioms constrained_sat

end SongTheta
end Thrackle
