From refinement.lib Require Import
     Prelude
     TransSystem
     LTSRefine.

(** * Example #12: Distributed counter

    A specification counter, and an implementation replicated counter in
    which each node holds a set of increment IDs. *)

(** ** Implementation: replicated counter *)
Module Impl.

  (* Represents a pair of unique id and value by which to increment. *)
  Record Inc : Type := mkInc { iId : nat; iVal : nat }.

  (* Typeclasses needed to use Inc with gmap and gset *)
  #[global] Instance Inc_EqDecision : EqDecision Inc := ltac:(auto_eqdec).
  #[global] Instance Inc_Countable : Countable Inc :=
    inj_countable' (λ i, (i.(iId), i.(iVal))) (λ p, mkInc p.1 p.2) ltac:(intros []; reflexivity).

  (* State of a single node. *)
  Record NodeSt : Type := mkNodeSt {
    seen : gset Inc; (* increment operations seen by the node *)
    count : nat;     (* sum of seen increments *)
  }.

  (* State of the whole system. *)
  Record St : Type := mkSt {
    nodes : gmap nat NodeSt;
  }.

  (* History of system events (ghost state) used for defining correctness. *)
  Variant Lb : Type :=
  | lbWrite (nid : nat) (inc : Inc)        (* completed write request at node nid resulting in increment inc *)
  | lbRead (nid : nat) (ret : nat)         (* complete read request at node nid resulting in return ret *)
  | lbShare (nid1 nid2 : nat) (inc : Inc). (* increment inc shared from nid1 to nid2 *)

  (* Initial state of a node: no increments seen and count of 0 *)
  Definition NodeInit (st : NodeSt) : Prop :=
    st = mkNodeSt ∅ 0.

  (* Initial state of system: all nodes have initial state *)
  Definition Init (st : St) : Prop :=
    map_Forall (λ _, NodeInit) st.(nodes).

  (* Update node state with increment operation *)
  Definition addInc (node : NodeSt) (inc : Inc) : NodeSt :=
    mkNodeSt ({[inc]} ∪ node.(seen)) (inc.(iVal) + node.(count)).

  (* Define how the storage system can change:
     1. a node processes a request or
     2. a node shares an increment with another *)
  Variant Step (st : St) : Lb → St → Prop :=
  (* Construct how the node processes a write request: *)
  | stepWrite
      (* a node in the system, *)
      (nid : nat) (node : NodeSt)
      (LOOKUP : st.(nodes) !! nid = Some node)
      (* an increment whose id is not equal to that of any other increment already performed, and *)
      (inc : Inc)
      (FRESH : ∀ nid1 node1
                 (LOOKUP : st.(nodes) !! nid1 = Some node1)
                 inc'
                 (ELEM_OF : inc' ∈ node1.(seen)),
                 inc'.(iId) ≠ inc.(iId))
      (* a new system state equal to that of the old except for the specified node, which has the increment added. *) 
      (st' : St)
      (NODES : st'.(nodes) = <[nid := addInc node inc]> st.(nodes))
    (* This constructs a step where the label is lbWrite. *)
    : Step st (lbWrite nid inc) st'
  (* Construct how the node processes a read request: *)
  | stepRead
      (* a node in the system, *)
      (nid : nat) (node : NodeSt)
      (LOOKUP : st.(nodes) !! nid = Some node)
    (* This constructs a step where the label is lbRead (system state is unchanged). *)
    : Step st (lbRead nid node.(count)) st
  | stepShare
  (* Construct how the nodes share an increment: *)
      (* two nodes, *)
      (nid1 : nat) (node1 : NodeSt)
      (LOOKUP1 : st.(nodes) !! nid1 = Some node1)
      (nid2 : nat) (node2 : NodeSt)
      (LOOKUP2 : st.(nodes) !! nid2 = Some node2)
      (* an increment seen by the first node but not the second node, and *)
      (inc : Inc)
      (ELEM_OF : inc ∈ node1.(seen))
      (NOT_ELEM_OF : inc ∉ node2.(seen))
      (* a new system state equal to that of the old except for the second node, which has the increment added. *)
      (st' : St)
      (NODES : st'.(nodes) = <[nid2 := addInc node2 inc]> st.(nodes))
    (* This constructs a step where the label is lbShare. *)
    : Step st (lbShare nid1 nid2 inc) st'.

  #[global] Instance LTS : LTSParams St Lb :=
    mkLTSParams (mkTSCom Init) Step.

End Impl.

Module ImplCorrect.

  Import Impl.

  (* Accumulate the set of all increments created in the system *)
  Definition allIncs (lbs : list Lb) : gset Inc :=
    foldl (λ acc lb,
      match lb with
      | lbWrite _ inc => {[inc]} ∪ acc
      | lbRead _ _ | lbShare _ _ _ => acc
      end) ∅ lbs.

  (* Correctness: For any execution of the system and a subsequent read, there exists a set of
     increments whose sum equals the returned value. *)
  Theorem impl_count_correct
    {lbs : list Lb} {st : St}
    (RCH : lreachable lbs st)
    nid ret st'
    (STEP : st ~[ lbRead nid ret ]~> st')
  : ∃ incs,
      incs ⊆ allIncs lbs ∧
      set_fold (λ inc acc, inc.(iVal) + acc) 0 incs = ret.
  Admitted.

End ImplCorrect.


(** ** Specification: counter *)
Module Spec.

  (* Abstract state of replicated system: all increments ever written *)
  Record St : Type := mkSt {
    incs : listset nat;
  }.

  Variant Lb : Type :=
  | lbWrite (n : nat)
  | lbRead (n : nat).

  Definition Init (st : St) : Prop :=
    st.(incs) = ∅.

  Inductive Step (st : St) : Lb → St → Prop :=
  | stepWrite st' n
      (INCS : st'.(incs) = {[n]} ∪ st.(incs))
    : Step st (lbWrite n) st'
  | stepRead st' subIncs
      (SUB_INCS : subIncs ⊆ st.(incs))
    : Step st (lbRead (set_fold Nat.add 0 subIncs)) st'.

  #[global] Instance LTS : LTSParams St Lb :=
    mkLTSParams (mkTSCom Init) Step.

End Spec.

Module SpecCorrect.

  Import Spec.

  Definition allIncs (lbs : list Lb) : listset nat :=
    foldl (λ acc lb, match lb with lbWrite i => {[i]} ∪ acc | lbRead _ => acc end) ∅ lbs.

  Theorem spec_count_correct
    {lbs : list Lb} {st : St}
    (RCH : lreachable lbs st)
    ret st'
    (STEP : st ~[ lbRead ret ]~> st')
  : ∃ incs,
      incs ⊆ allIncs lbs ∧
      set_fold Nat.add 0 incs = ret.
  Admitted.

End SpecCorrect.


Definition incSum (incs : gset Impl.Inc) : nat :=
  set_fold (λ inc acc, inc.(Impl.iVal) + acc) 0 incs.

#[global] Instance DistCounter_LTSRefRel : LTSRefRel Impl.St Spec.St (A:=unit) := {|
  LTSStRel := λ _ _ implSt _ specSt,
    (∀ nid node
       (LOOKUP : implSt.(Impl.nodes) !! nid = Some node),
       set_map Impl.iVal node.(Impl.seen) ⊆ specSt.(Spec.incs) ∧
       incSum node.(Impl.seen) = node.(Impl.count));
  LTSLbRel := λ _ _ _ _ _ implLb specLbs,
    match implLb with
    | Impl.lbWrite nid inc => specLbs = [Spec.lbWrite inc.(Impl.iVal)]
    | Impl.lbRead nid ret => specLbs = [Spec.lbRead ret]
    | Impl.lbShare _ _ _ => specLbs = []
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
