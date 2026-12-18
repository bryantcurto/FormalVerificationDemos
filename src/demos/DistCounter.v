From refinement.lib Require Import
     Prelude
     TransSystem
     LTSRefine.

(** * Example #12: Distributed counter

    A specification counter, and an implementation replicated counter in
    which each node holds a set of increment IDs. *)

(** ** Specification: counter *)
Module Spec.

  Record St : Type := mkSt {
    count : nat;
  }.

  Variant Lb : Type :=
  | lbInc (n : nat).

  Definition Init (st : St) : Prop :=
    st.(count) = 0.

  Inductive Step (st : St) : Lb → St → Prop :=
  | stepInc st' n
      (COUNT : st'.(count) = st.(count) + n)
    : Step st (lbInc n) st'.

  #[global] Instance LTS : LTSParams St Lb :=
    mkLTSParams (mkTSCom Init) Step.

End Spec.

(** ** Implementation: replicated counter *)
Module Impl.

  (* Inc represents a pair: unique increment id, value by which to increment *)
  Record Inc : Type := mkInc { iId : nat; iVal : nat }.

  #[global] Instance Inc_EqDecision : EqDecision Inc := ltac:(auto_eqdec).
  #[global] Instance Inc_Countable : Countable Inc :=
    inj_countable' (λ i, (i.(iId), i.(iVal))) (λ p, mkInc p.1 p.2) ltac:(intros []; reflexivity).

  Record NodeSt : Type := mkNodeSt {
    seen : gset Inc;
    count : nat;
  }.

  Record St : Type := mkSt {
    nodes : gmap nat NodeSt;
  }.

  (* The [IncLb] label reports the system-wide count after the step. It is an
     observer's view, not something node [i] computes. *)
  Variant Lb : Type :=
  | lbInc (inc : Inc)
  | lbTau.

  Definition Init (st : St) : Prop :=
    map_Forall (λ _ v, v = mkNodeSt ∅ 0) st.(nodes).

  Definition addInc (node : NodeSt) (inc : Inc) : NodeSt :=
    mkNodeSt ({[inc]} ∪ node.(seen)) (inc.(iVal) + node.(count)).

  Inductive Step (st : St) : Lb → St → Prop :=
  | stepInc nid node inc st'
      (LOOKUP : st.(nodes) !! nid = Some node)
      (FRESH : ∀ nid1 node1
                 (LOOKUP : st.(nodes) !! nid1 = Some node1)
                 inc'
                 (ELEM_OF : inc' ∈ node1.(seen)),
                 inc'.(iId) ≠ inc.(iId))
      (NODES : st'.(nodes) = <[nid := addInc node inc]> st.(nodes))
    : Step st (lbInc inc) st'
  | stepTau nid1 node1 nid2 node2 inc st'
      (LOOKUP1 : st.(nodes) !! nid1 = Some node1)
      (LOOKUP2 : st.(nodes) !! nid2 = Some node2)
      (ELEM_OF : inc ∈ node1.(seen))
      (NOT_ELEM_OF : inc ∉ node2.(seen))
      (NODES : st'.(nodes) = <[nid2 := addInc node2 inc]> st.(nodes))
    : Step st lbTau st'.

  #[global] Instance LTS : LTSParams St Lb :=
    mkLTSParams (mkTSCom Init) Step.

End Impl.

Module SpecCorrect.

  Import Spec.

  Definition countIncs (lbs : list Lb) : nat :=
    foldl (λ acc lb, match lb with lbInc v => v + acc end) 0 lbs.

  Theorem spec_count_correct
    {lbs : list Lb} {st : St}
    (RCH : lreachable lbs st)
  : countIncs lbs = st.(count).
  Admitted.

End SpecCorrect.

Module ImplCorrect.

  Import Impl.

  Definition countIncs (lbs : list Lb) (incs : gset Inc) : nat :=
    foldl (λ acc lb,
      match lb with
      | lbInc inc =>
        if decide (inc ∈ incs) then inc.(Impl.iVal) + acc else acc
      | lbTau => acc
      end) 0 lbs.

Theorem impl_count_correct
  {lbs : list Impl.Lb} {st : Impl.St}
  (RCH : lreachable lbs st)
  nid node
  (LOOKUP : st.(Impl.nodes) !! nid = Some node)
: ∃ incs : gset Inc,
    countIncs lbs incs = node.(count).
Admitted.

Definition incSum (incs : gset Inc) : nat :=
  set_fold (λ inc sum, inc.(Impl.iVal) + sum) 0 incs.

Definition allIncs (st : Impl.St) : gset Inc :=
  map_fold (λ _ node acc, node.(Impl.seen) ∪ acc) ∅ st.(Impl.nodes).

#[global] Instance DistCounter_LTSRefRel : LTSRefRel Impl.St Spec.St (A:=unit) := {|
  LTSStRel := λ _ _ implSt _ specSt,
    (∀ nid node
       (LOOKUP : implSt.(Impl.nodes) !! nid = Some node),
        incSum node.(Impl.seen) = node.(Impl.count)) ∧
    (incSum (allIncs implSt) = specSt.(Spec.count));
  LTSLbRel := λ _ _ _ _ _ implLb specLbs,
    match implLb with
    | Impl.lbInc inc => specLbs = [Spec.lbInc inc.(Impl.iVal)]
    | Impl.lbTau => specLbs = []
    end;
  LTSCond := λ _ _ _, True;
|}.

Lemma DistCounter_LTSRefineInit : LTSRefineInit Impl.St Spec.St (A:=unit).
Admitted.

Lemma DistCounter_LTSRefineStep : LTSRefineStep Impl.St Spec.St (A:=unit).
Admitted.

Lemma DistCounter_LTSStepCond : LTSStepCond Impl.St Spec.St (A:=unit).
Proof. intros ? **. cbn. apply I. Qed.

#[global] Instance DistCounter_LTSRefInitStep : LTSRefInitStep Impl.St Spec.St (A:=unit) := {|
  ltsRefInitStep := {| lts_refine_step := DistCounter_LTSRefineStep |};
  lts_refine_init := DistCounter_LTSRefineInit;
  lts_step_cond := DistCounter_LTSStepCond;
|}.
