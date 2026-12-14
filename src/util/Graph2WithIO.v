From coqutil Require Import Semantics.OmniSmallstepCombinators.
From coqutil Require Import Eqb Tactics Tactics.fwd.
From Stdlib Require Import List Permutation Relations.
From Datalog Require Import Smallstep FinTypeclass Function List Relations Eqb Tactics IOGraph.
From Datalog Require Import Pftree.

Import ListNotations.

Module comp_graph.
  Class spec (message : Type) (node_id : nodeT) :=
    { worker_state : Type;
      worker_label : Type;
      forward : source -> destn -> message -> bool;
      worker_step : node_id -> worker_state -> IO_event worker_label message -> worker_state -> Prop;
      worker_init : node_id -> worker_state }.

  Module node.
    Section __.
      Context {message node_id} {cg : spec message node_id}.

      Record node :=
        { worker : worker_state;
          trace : list (IO_event worker_label message);
          inbox : list message }.

      Definition enqueue inps (st : node) : node :=
        {| worker := st.(worker);
          trace := st.(trace);
          inbox := inps ++ st.(inbox) |}.
    End __.
  End node. Abbreviation node := node.node.

  Module label.
    Variant label {message node_id} {cg : spec message node_id} :=
    | receive (_ : node) (_ : message)
    | run (_ : node) (_ : worker_label)
    | emit (_ : message).
  End label. Abbreviation label := label.label.

  Section __.
    Context {message node_id} {cg : spec message node_id}.
    Context {node_id_eqb : Eqb node_id} {node_id_eqb_ok : Eqb_ok node_id_eqb} {node_fin : Fin.Fin node_id}.

    Record comp_graph :=
      { nodes : node_id -> node;
        outbox : list message }.

    Definition put_node (gs : comp_graph) n ns' :=
      {| nodes := fun_put gs.(nodes) n ns';
        outbox := gs.(outbox) |}.

  Definition forward_to (keep : destn -> message -> bool) (msgs : list message) (gs : graph_state) : graph_state :=
    {| graph_nodes := fun n => enqueue (filter (keep (node_destn n)) msgs) (gs.(graph_nodes) n);
      graph_output_queue := filter (keep output_destn) msgs ++ gs.(graph_output_queue) |}.

  Definition gns_run n (ns : graph_node_state) (e : nevent) (ns' : graph_node_state) :=
    exists st',
      node_step n ns.(gns_node_state) e st' /\
        ns' = {| gns_node_state := st';
                gns_trace := e :: ns.(gns_trace);
                gns_queue := ns.(gns_queue) |}.

  Definition gns_receive n (ns : graph_node_state) m ns' :=
    exists ms1 ms2,
      ns.(gns_queue) = ms1 ++ m :: ms2 /\
        gns_run n {| gns_node_state := ns.(gns_node_state);
                    gns_trace := ns.(gns_trace);
                    gns_queue := ms1 ++ ms2 |} (I_event m) ns'.

  Variant graph_step : graph_state -> IO_event graph_label message -> graph_state -> Prop :=
  | gstep_input gs m :
    graph_step gs (I_event m) (forward_to (forward input_source) [m] gs)
  | gstep_run n gs ns' lbl outs :
    gns_run n (gs.(graph_nodes) n) (O_event lbl outs) ns' ->
    graph_step gs (O_event (run n lbl) []) (forward_to (forward (node_source n)) outs (put_node gs n ns'))
  | gstep_receive gs n m ns' :
    gns_receive n (gs.(graph_nodes) n) m ns' ->
    graph_step gs (O_event (receive n m) []) (put_node gs n ns')
  | gstep_output gs q1 m q2 :
    gs.(graph_output_queue) = q1 ++ m :: q2 ->
    graph_step gs (O_event (emit m) [m])
               {| graph_nodes := gs.(graph_nodes);
                 graph_output_queue := q1 ++ q2 |}.

  Definition outputs_at (gs : graph_state) (t : list (IO_event graph_label message)) (n : source) :=
    match n with
    | input_source => flat_map inputs_of t
    | node_source n' => flat_map outputs_of (gs.(graph_nodes) n').(gns_trace)
    end.

  Definition inputs_at (gs : graph_state) (t : list (IO_event graph_label message)) n :=
    match n with
    | output_destn => flat_map outputs_of t
    | node_destn n' => flat_map inputs_of (gs.(graph_nodes) n').(gns_trace)
    end.

  Definition queue_at (gs : graph_state) d :=
    match d with
    | output_destn => gs.(graph_output_queue)
    | node_destn n => (gs.(graph_nodes) n).(gns_queue)
    end.





End comp_graph. Abbreviation comp_graph := comp_graph.comp_graph.

Module logic_sem.
  Class logic_sem {message : Type} {node : nodeT} {claim : Type} :=
    { interp_claim : source -> claim -> list message -> Prop;
      npred_transf : node -> list message -> claim -> Prop;
      safe : source -> list message -> Prop;
      combines : node -> list (source * claim) -> claim -> Prop }.
  Arguments logic_sem : clear implicits.
End logic_sem. Abbreviation logic_sem := logic_sem.logic_sem.

Import graph_sem logic_sem.

Section __.
  Context {message label : Type} {node : nodeT} {node_fin : Fin.Fin node} {node_state claim : Type}.
  Context {G : graph_sem message label node node_state} {L : logic_sem message node claim}.

  Definition inputs_of_outputs (outputs : source -> list message) destn :=
    flat_map (fun n => filter (forward n destn) (outputs n)) (Fin.all _).

  (*TODO can we just have d of type node?*)
  Definition safe_inputs (d : destn) (inps : list message) :=
    exists ojs,
      (forall n', safe n' (ojs n')) /\
        Permutation inps (inputs_of_outputs ojs d).

  Definition suffices loc (hyps : list (source * claim)) P :=
    forall ojs,
      (forall n', safe n' (ojs n')) ->
      (forall c s, In (s, c) hyps -> interp_claim s c (ojs s)) ->
      npred_transf loc (inputs_of_outputs ojs (node_destn loc)) P.

  Definition decomposes ojs d (Q : list message -> Prop) :=
    exists hyps,
      (forall c s, In (s, c) hyps -> interp_claim s c (ojs s)) /\
        forall ojs',
          (forall n', safe n' (ojs' n')) ->
          (forall c s, In (s, c) hyps -> interp_claim s c (ojs' s)) ->
          Q (inputs_of_outputs ojs' d).
End __.

Module graph_ok.
  Section __.
    Context {message label : Type} {node : nodeT} {node_fin : Fin.Fin node} {node_state claim : Type}.

    Class graph_ok (G : graph_sem message label node node_state) (L : logic_sem message node claim) :=
      { nodes_input_total : forall n, input_total (node_step n);

        safe_mono : forall n, multiset_monotone_dec (safe n);

        safe_nothing : forall n, safe n [];

        interp_claim_mono : forall n c inps inps',
          interp_claim n c inps ->
          submultiset inps inps' ->
          safe n inps' ->
          interp_claim n c inps';

        safe_preserved : forall n t st,
          star (node_step n) (init n) t st ->
          safe_inputs (node_destn n) (flat_map inputs_of t) ->
          safe (node_source n) (flat_map outputs_of t);

        npred_transf_sound : forall n t P st,
          npred_transf n (flat_map inputs_of t) P ->
          safe_inputs (node_destn n) (flat_map inputs_of t) ->
          star (node_step n) (init n) t st ->
          eventually (will_step (node_step n) (safe_inputs (node_destn n))) (fun '(_, t') => interp_claim (node_source n) P (flat_map outputs_of t')) (st, t);

        npred_transf_complete : forall n t st P,
          star (node_step n) (init n) t st ->
          safe_inputs (node_destn n) (flat_map inputs_of t) ->
          interp_claim (node_source n) P (flat_map outputs_of t) ->
          npred_transf n (flat_map inputs_of t) P;

        combines_sound : forall loc hyps P, combines loc hyps P -> suffices loc hyps P;

        combines_complete : forall n ojs P,
          (forall n', safe n' (ojs n')) ->
          npred_transf n (inputs_of_outputs ojs (node_destn n)) P ->
          exists hyps,
            (forall c s, In (s, c) hyps -> interp_claim s c (ojs s)) /\
              combines n hyps P;

        npred_transf_mono_inc : forall n inps inps' P,
          npred_transf n inps P ->
          safe_inputs (node_destn n) inps' ->
          submultiset inps inps' ->
          npred_transf n inps' P }.
  End __.
End graph_ok. Abbreviation graph_ok := graph_ok.graph_ok.

Import graph_ok.

Section __.
  Context {message label : Type} {node : nodeT}.
  Context {node_eqb : Eqb node} {node_eqb_ok : Eqb_ok node_eqb} {node_fin : Fin.Fin node}.
  Context {node_state claim : Type}.
  Context {G : graph_sem message label node node_state} {L : logic_sem message node claim}.
  Context {Hok : graph_ok G L}.

  Definition combines_at_src (sc : source * claim) (hyps : list (source * claim)) :=
    exists n c, sc = (node_source n, c) /\ combines n hyps c.

  Definition input_claims inputs (sc : source * claim) : Prop :=
    let (s, P) := sc in
    match s with
    | input_source => interp_claim input_source P inputs
    | node_source loc => interp_claim (node_source loc) P []
    end.

  Definition graph_sat inputs :=
    pftree combines_at_src (input_claims inputs).

  Definition init_gns n : graph_node_state :=
    {| gns_node_state := init n;
      gns_trace := [];
      gns_queue := [] |}.

  Definition init_graph_state : graph_state :=
    {| graph_nodes := init_gns; graph_output_queue := [] |}.

  Lemma outputs_at_forward_to keep msgs gs t n :
    outputs_at (forward_to keep msgs gs) t n = outputs_at gs t n.
  Proof. destruct n; reflexivity. Qed.

  Lemma outputs_at_put_node gs t n ns m :
    outputs_at (put_node gs n ns) t m =
      if eqb m (node_source n) then flat_map outputs_of ns.(gns_trace) else outputs_at gs t m.
  Proof.
    cbv [outputs_at put_node fun_put]. destr (eqb m (node_source n)); cbn [graph_nodes].
    - rewrite_true (eqb n n) by reflexivity. reflexivity.
    - destruct m as [m|]; [ | reflexivity ]. rewrite_false (eqb m n) by congruence. reflexivity.
  Qed.

  Lemma messages_conserved_step gs t e gs' d :
    (forall d', Permutation (inputs_of_outputs (outputs_at gs t) d') (inputs_at gs t d' ++ queue_at gs d')) ->
    graph_step gs e gs' ->
    Permutation (inputs_of_outputs (outputs_at gs' (e :: t)) d) (inputs_at gs' (e :: t) d ++ queue_at gs' d).
  Proof.
    intros Hcons Hstep. invert Hstep.
    - transitivity (filter (forward input_source d) [m] ++ inputs_of_outputs (outputs_at gs t) d).
      + apply flat_map_app_at_perm with (a := input_source).
        * apply Fin.all_NoDup.
        * apply Fin.all_Full.
        * intros [a'|] ?; [ reflexivity | congruence ].
        * apply (filter_app _ [m]).
      + cbv [inputs_at queue_at forward_to enqueue]. destruct d; cbn;
          symmetry; apply perm_ins; symmetry; apply Hcons.
    - cbv [gns_run] in *. fwd.
      transitivity (filter (forward (node_source n) d) outs ++ inputs_of_outputs (outputs_at gs t) d).
      + apply flat_map_app_at_perm with (a := node_source n).
        * apply Fin.all_NoDup.
        * apply Fin.all_Full.
        * intros a' ?. cbv beta. rewrite outputs_at_forward_to, outputs_at_put_node.
          rewrite_false (eqb a' (node_source n)) by assumption. destruct a'; reflexivity.
        * cbv beta. rewrite outputs_at_forward_to, outputs_at_put_node.
          rewrite_true (eqb (node_source n) (node_source n)) by reflexivity.
          apply filter_app.
      + cbv [inputs_at queue_at forward_to enqueue put_node fun_put]. cbn [graph_nodes graph_output_queue].
        destruct d as [dst|].
        * destr (eqb dst n); cbn; symmetry; apply perm_ins; symmetry; apply Hcons.
        * cbn. symmetry. apply perm_ins. symmetry. apply Hcons.
    - cbv [gns_receive gns_run] in *. fwd.
      transitivity (inputs_of_outputs (outputs_at gs t) d).
      + apply Permutation_of_eq, flat_map_ext. intros k.
        rewrite outputs_at_put_node. destr (eqb k (node_source n)); [ reflexivity | destruct k; reflexivity ].
      + rewrite Hcons. cbv [inputs_at queue_at put_node fun_put]. cbn [graph_nodes graph_output_queue].
        destruct d as [dst|]; [ | reflexivity ].
        destr (eqb dst n); cbn.
        * rewrite Hp0. apply perm_recv.
        * reflexivity.
    - transitivity (inputs_of_outputs (outputs_at gs t) d); [ reflexivity | ].
      rewrite Hcons. destruct d as [dst|]; [ reflexivity | ].
      cbv [inputs_at queue_at]. cbn. rewrite H. apply perm_recv.
  Qed.

  Lemma messages_conserved gs t d :
    star graph_step init_graph_state t gs ->
    Permutation (inputs_of_outputs (outputs_at gs t) d) (inputs_at gs t d ++ queue_at gs d).
  Proof.
    intros H. revert d. induction H; intros d.
    - cbv [inputs_of_outputs]. rewrite flat_map_all_nil by (intros []; reflexivity). destruct d; reflexivity.
    - eapply messages_conserved_step; eassumption.
  Qed.

  Lemma pool_submultiset_step gs t e gs' d :
    graph_step gs e gs' ->
    submultiset (inputs_at gs t d) (inputs_at gs' (e :: t) d) /\
      submultiset (inputs_at gs t d ++ queue_at gs d) (inputs_at gs' (e :: t) d ++ queue_at gs' d).
  Proof.
    intros Hstep. invert Hstep.
    - cbv [inputs_at queue_at forward_to enqueue]. destruct d; cbn;
        split; auto using submultiset_refl, submultiset_app_mid.
    - cbv [gns_run] in *. fwd. cbv [inputs_at queue_at forward_to enqueue put_node fun_put].
      cbn [graph_nodes graph_output_queue]. destruct d as [dst|].
      + destr (eqb dst n); cbn; split; auto using submultiset_refl, submultiset_app_mid.
      + cbn. split; auto using submultiset_refl, submultiset_app_mid.
    - cbv [gns_receive gns_run] in *. fwd. cbv [inputs_at queue_at put_node fun_put].
      cbn [graph_nodes graph_output_queue]. destruct d as [dst|]; [ | split; apply submultiset_refl ].
      destr (eqb dst n); cbn; split; auto using submultiset_refl, submultiset_cons.
      rewrite Hp0. apply submultiset_perm. apply perm_recv.
    - destruct d as [dst|]; [ split; apply submultiset_refl | ].
      cbv [inputs_at queue_at]. cbn. split; [ apply submultiset_cons | ].
      rewrite H. apply submultiset_perm. apply perm_recv.
  Qed.

  Lemma pool_submultiset gs t t' gs' d :
    star graph_step gs t' gs' ->
    submultiset (inputs_at gs t d) (inputs_at gs' (t' ++ t) d) /\
      submultiset (inputs_at gs t d ++ queue_at gs d) (inputs_at gs' (t' ++ t) d ++ queue_at gs' d).
  Proof.
    induction 1.
    - split; apply submultiset_refl.
    - apply pool_submultiset_step with (t := t0 ++ t) (d := d) in H0. fwd.
      split; eapply submultiset_trans; eassumption.
  Qed.

  Lemma eventually_received gs t d base owed :
    submultiset base (inputs_at gs t d) ->
    submultiset (base ++ owed) (inputs_at gs t d ++ queue_at gs d) ->
    eventually (will_step graph_step (safe input_source))
      (fun '(gs', t') => submultiset (base ++ owed) (inputs_at gs' t' d)) (gs, t).
  Proof.
    revert base gs t. induction owed as [|m owed IH]; intros base gs t Hbase Howed.
    - apply eventually_done. rewrite app_nil_r. assumption.
    - apply eventually_step with
        (midset := fun '(gs', t') =>
                     submultiset (base ++ [m]) (inputs_at gs' t' d) /\
                       submultiset (base ++ m :: owed) (inputs_at gs' t' d ++ queue_at gs' d)).
      + exists (match d with node_destn dst => receive dst m | output_destn => emit m end).
        intros gs' t' Hreach _.
        apply pool_submultiset with (t := t) (d := d) in Hreach. destruct Hreach as [HR HRQ].
        apply (submultiset_trans _ _ _ Hbase) in HR.
        apply (submultiset_trans _ _ _ Howed) in HRQ.
        destruct (submultiset_snoc_or_in _ _ _ _ _ HR HRQ) as [Hdone|Hq].
        * left. split; assumption.
        * right. apply in_split in Hq. destruct Hq as (ms1 & ms2 & Hq). destruct d as [dst|].
          -- destruct (nodes_input_total dst (gs'.(graph_nodes) dst).(gns_node_state) m) as [st' Hst'].
             do 2 eexists. split.
             ++ constructor. exists ms1, ms2. split; [exact Hq|]. eexists. split; [exact Hst'|reflexivity].
             ++ cbv [inputs_at queue_at put_node fun_put]. cbn [graph_nodes]. simpl.
                rewrite_true (eqb dst dst) by reflexivity. split.
                ** eapply submultiset_perm_l; [apply Permutation_cons_append|].
                   apply submultiset_cons_mono. assumption.
                ** eapply submultiset_perm_r; [apply perm_recv|]. rewrite <- Hq. assumption.
          -- do 2 eexists. split.
             ++ constructor. exact Hq.
             ++ cbv [inputs_at queue_at]. cbn. split.
                ** eapply submultiset_perm_l; [apply Permutation_cons_append|].
                   apply submultiset_cons_mono. assumption.
                ** eapply submultiset_perm_r; [apply perm_recv|]. rewrite <- Hq. assumption.
      + intros [gs' t'] [].
        replace (base ++ m :: owed) with ((base ++ [m]) ++ owed) in * by (rewrite <- app_assoc; reflexivity).
        auto.
  Qed.

  Lemma drain_queues gs t d :
    eventually (will_step graph_step (safe input_source))
      (fun '(gs', t') => submultiset (inputs_at gs t d ++ queue_at gs d) (inputs_at gs' t' d))
      (gs, t).
  Proof. apply eventually_received; apply submultiset_refl. Qed.

  Lemma sent_msgs_eventually_received gs t d :
    star graph_step init_graph_state t gs ->
    eventually (will_step graph_step (safe input_source))
      (fun '(gs', t') => submultiset (inputs_of_outputs (outputs_at gs t) d) (inputs_at gs' t' d))
      (gs, t).
  Proof.
    intros Hreach. eapply eventually_weaken; [apply drain_queues|].
    intros [gs' t'] H. eapply submultiset_perm_l; [|exact H].
    symmetry. apply messages_conserved. assumption.
  Qed.

  Lemma inputs_of_outputs_mono ojs ojs' dst :
    (forall n, submultiset (ojs n) (ojs' n)) ->
    submultiset (inputs_of_outputs ojs dst) (inputs_of_outputs ojs' dst).
  Proof. intros H. apply submultiset_flat_map. intros n. apply submultiset_filter, H. Qed.

  Lemma In_inputs_of_outputs ojs dst m :
    In m (inputs_of_outputs ojs dst) <-> exists n, In m (ojs n) /\ forward n dst m = true.
  Proof.
    cbv [inputs_of_outputs]. rewrite in_flat_map. split.
    - intros (n & _ & Hin). apply filter_In in Hin. eauto.
    - intros (n & Hin & Hfw). exists n. split; [ apply Fin.all_Full | apply filter_In; auto ].
  Qed.

  Lemma inputs_of_outputs_cut ojs1 ojs2 inps d :
    (forall n, submultiset (ojs1 n) (ojs2 n)) ->
    submultiset (inputs_of_outputs ojs1 d) inps ->
    submultiset inps (inputs_of_outputs ojs2 d) ->
    exists ojs,
      (forall n, submultiset (ojs1 n) (ojs n) /\ submultiset (ojs n) (ojs2 n)) /\
        Permutation (inputs_of_outputs ojs d) inps.
  Proof.
    intros H12 (R & HR) H2.
    destruct (Fin.choice (fun n rest => Permutation (ojs2 n) (ojs1 n ++ rest)) H12) as (rest & Hrest).
    assert (HRsub : submultiset R (inputs_of_outputs rest d)).
    { apply (submultiset_app_inv_l (inputs_of_outputs ojs1 d)).
      eapply submultiset_perm_l; [ exact HR | ].
      eapply submultiset_trans; [ exact H2 | ].
      eapply submultiset_trans.
      - apply submultiset_flat_map. intros n. apply submultiset_filter, submultiset_perm, Hrest.
      - apply submultiset_perm, flat_map_app_perm. intros n. apply filter_app. }
    apply submultiset_flat_map_split in HRsub; [ | apply Fin.all_NoDup ].
    destruct HRsub as (g & Hg & Hgsub).
    exists (fun n => ojs1 n ++ g n). split.
    - intros n. split.
      + apply submultiset_app_r.
      + eapply submultiset_perm_r; [ symmetry; apply Hrest | ].
        apply submultiset_app_head. eapply submultiset_trans; [ apply Hgsub | apply filter_submultiset ].
    - etransitivity; [ apply flat_map_app_perm; intros n; apply filter_app | ].
      rewrite HR. apply Permutation_app_head. rewrite Hg.
      apply Permutation_of_eq, flat_map_ext. intros n. eapply filter_id_submultiset. apply Hgsub.
  Qed.

  Lemma safe_inputs_mono d : multiset_monotone_dec (safe_inputs d).
  Proof.
    intros inps' inps (ojs & Hsafe & Hperm) Hsub.
    apply (submultiset_perm_r _ _ _ Hperm) in Hsub.
    apply submultiset_flat_map_split in Hsub; [ | apply Fin.all_NoDup ].
    destruct Hsub as (g & Hg & Hgsub). exists g. split.
    - intros n'. eapply safe_mono; [ apply Hsafe | ].
      eapply submultiset_trans; [ apply Hgsub | apply filter_submultiset ].
    - rewrite Hg. apply Permutation_of_eq, flat_map_ext_in. intros n' _.
      symmetry. eapply filter_id_submultiset. apply Hgsub.
  Qed.

  Lemma node_steps_of_graph_steps gs t gs' n :
    star graph_step gs t gs' ->
    exists tn, star (node_step n) (gs.(graph_nodes) n).(gns_node_state) tn (gs'.(graph_nodes) n).(gns_node_state) /\
                 (gs'.(graph_nodes) n).(gns_trace) = tn ++ (gs.(graph_nodes) n).(gns_trace).
  Proof.
    induction 1.
    - exists []. split; [ apply star_refl | reflexivity ].
    - destruct IHstar as (tn & Htn & Htr). invert H0.
      + exists tn. split; assumption.
      + cbv [gns_run] in *. fwd. cbv [forward_to enqueue put_node fun_put]. cbn [graph_nodes].
        destr (eqb n n0); cbn; [ | exists tn; split; assumption ].
        eexists. split.
        * eauto using star_step.
        * cbn. congruence.
      + cbv [gns_receive gns_run] in *. fwd. cbv [put_node fun_put]. cbn [graph_nodes].
        destr (eqb n n0); cbn; [ | exists tn; split; assumption ].
        eexists. split.
        * eauto using star_step.
        * cbn. congruence.
      + exists tn. split; assumption.
  Qed.

  Lemma node_steps_of_graph_steps_init gs t n :
    star graph_step init_graph_state t gs ->
    star (node_step n) (init n) (gs.(graph_nodes) n).(gns_trace) (gs.(graph_nodes) n).(gns_node_state).
  Proof.
    intros H. apply node_steps_of_graph_steps with (n := n) in H. destruct H as (tn & Htn & Htr).
    cbn in Htr. rewrite Htr, app_nil_r. exact Htn.
  Qed.

  Lemma graph_is_safe gs t s :
    star graph_step init_graph_state t gs ->
    safe input_source (flat_map inputs_of t) ->
    safe s (outputs_at gs t s).
  Proof.
    intros H. revert s. induction H; intros s Hinp.
    - destruct s; apply safe_nothing.
    - assert (Hinp' : safe input_source (flat_map inputs_of t0)).
      { eapply safe_mono; [ exact Hinp | apply submultiset_app_l ]. }
      invert H0.
      + destruct s; [ apply IHstar, Hinp' | assumption ].
      + cbv [gns_run] in *. fwd. rewrite outputs_at_forward_to, outputs_at_put_node.
        destr (eqb s (node_source n)); [ | destruct s; apply IHstar, Hinp' ].
        eapply safe_preserved; cbn.
        * eauto using star_step, node_steps_of_graph_steps_init.
        * eapply safe_inputs_mono.
          -- exists (outputs_at s' t0). split; [ intros; apply IHstar, Hinp' | reflexivity ].
          -- eapply submultiset_perm_r; [ | apply submultiset_app_r ].
             symmetry. apply messages_conserved. assumption.
      + cbv [gns_receive gns_run] in *. fwd. rewrite outputs_at_put_node.
        destr (eqb s (node_source n)); [ apply IHstar, Hinp' | destruct s; apply IHstar, Hinp' ].
      + destruct s; apply IHstar, Hinp'.
  Qed.

  Lemma graph_inputs_safe gs t d :
    star graph_step init_graph_state t gs ->
    safe input_source (flat_map inputs_of t) ->
    safe_inputs d (inputs_at gs t d).
  Proof.
    intros H Hinp. eapply safe_inputs_mono.
    - exists (outputs_at gs t). split; [ eauto using graph_is_safe | reflexivity ].
    - eapply submultiset_perm_r; [ | apply submultiset_app_r ].
      symmetry. apply messages_conserved. assumption.
  Qed.

  Lemma graph_will_step_of_node_will_step gs t n P :
    star graph_step init_graph_state t gs ->
    will_step (node_step n) (safe_inputs (node_destn n))
      ((gs.(graph_nodes) n).(gns_node_state), (gs.(graph_nodes) n).(gns_trace)) P ->
    will_step graph_step (safe input_source) (gs, t)
      (fun '(gs', _) => P ((gs'.(graph_nodes) n).(gns_node_state), (gs'.(graph_nodes) n).(gns_trace))).
  Proof.
    intros Hreach (lbl & Hwill). exists (run n lbl). intros gs' t' Hgs' Hsafe.
    destruct (node_steps_of_graph_steps _ _ _ n Hgs') as (tn & Htn & Htr).
    destruct (Hwill _ _ Htn) as [HP | (s'' & outs & Hstep & HP)].
    - rewrite <- Htr. apply (graph_inputs_safe _ (t' ++ t) (node_destn n)).
      + eapply star_app; eassumption.
      + assumption.
    - left. cbv beta iota. rewrite Htr. assumption.
    - right. do 2 eexists. split.
      + econstructor. exists s''. split; [ exact Hstep | reflexivity ].
      + cbv [forward_to enqueue put_node fun_put]. cbn [graph_nodes].
        rewrite_true (eqb n n) by reflexivity. cbn. rewrite Htr. assumption.
  Qed.

  Lemma graph_eventually_of_node_eventually gs t n P :
    star graph_step init_graph_state t gs ->
    eventually (will_step (node_step n) (safe_inputs (node_destn n))) P
      ((gs.(graph_nodes) n).(gns_node_state), (gs.(graph_nodes) n).(gns_trace)) ->
    eventually (will_step graph_step (safe input_source))
      (fun '(gs', _) => P ((gs'.(graph_nodes) n).(gns_node_state), (gs'.(graph_nodes) n).(gns_trace))) (gs, t).
  Proof.
    intros Hreach Hev. remember ((gs.(graph_nodes) n).(gns_node_state), (gs.(graph_nodes) n).(gns_trace)) as st eqn:E.
    revert gs t Hreach E. induction Hev; intros gs t Hreach E; subst.
    - apply eventually_done. assumption.
    - apply eventually_step with
        (midset := fun '(gs', t') =>
                     star graph_step init_graph_state t' gs' /\
                       midset ((gs'.(graph_nodes) n).(gns_node_state), (gs'.(graph_nodes) n).(gns_trace))).
      + apply will_step_reach. eapply will_step_impl.
        * apply graph_will_step_of_node_will_step; eassumption.
        * intros [gs' t'] Hm Hr. cbv [reachable] in Hr. fwd. split.
          -- eapply star_app; eassumption.
          -- exact Hm.
      + intros [gs' t'] []. eauto.
  Qed.

  Lemma step_sat_sound gs t dst P :
    star graph_step init_graph_state t gs ->
    safe input_source (flat_map inputs_of t) ->
    npred_transf dst (inputs_of_outputs (outputs_at gs t) (node_destn dst)) P ->
    eventually (will_step graph_step (safe input_source))
      (fun '(gs', t') => interp_claim (node_source dst) P (outputs_at gs' t' (node_source dst))) (gs, t).
  Proof.
    intros Hreach Hsafe Htrans.
    eapply eventually_trans.
    { apply eventually_will_step_annotate. apply sent_msgs_eventually_received with (d := node_destn dst). assumption. }
    intros [gs' t'] ((tr & Hstar & -> & Hsafe') & Hrecv).
    eapply eventually_weaken.
    { apply graph_eventually_of_node_eventually.
      - eapply star_app; eassumption.
      - apply npred_transf_sound.
        + eapply npred_transf_mono_inc.
          * eassumption.
          * apply (graph_inputs_safe _ (tr ++ t) (node_destn dst)).
            -- eapply star_app; eassumption.
            -- auto.
          * assumption.
        + apply (graph_inputs_safe _ (tr ++ t) (node_destn dst)).
          * eapply star_app; eassumption.
          * auto.
        + apply node_steps_of_graph_steps_init with (t := tr ++ t). eapply star_app; eassumption. }
    intros [gs'' t''] HP. exact HP.
  Qed.

  Lemma outputs_at_mono s t e s' n :
    graph_step s e s' ->
    submultiset (outputs_at s t n) (outputs_at s' (e :: t) n).
  Proof.
    intros Hstep. invert Hstep.
    - destruct n; [ apply submultiset_refl | apply submultiset_cons ].
    - cbv [gns_run] in *. fwd. rewrite outputs_at_forward_to, outputs_at_put_node.
      destr (eqb n (node_source n0)); [ apply submultiset_app_l | destruct n; apply submultiset_refl ].
    - cbv [gns_receive gns_run] in *. fwd. rewrite outputs_at_put_node.
      destr (eqb n (node_source n0)); [ apply submultiset_refl | destruct n; apply submultiset_refl ].
    - destruct n; apply submultiset_refl.
  Qed.

  Lemma outputs_at_mono_star gs t t' gs' n :
    star graph_step gs t' gs' ->
    submultiset (outputs_at gs t n) (outputs_at gs' (t' ++ t) n).
  Proof.
    induction 1; [ apply submultiset_refl | ].
    eapply submultiset_trans; [ eassumption | eapply outputs_at_mono; eassumption ].
  Qed.

  Lemma eventually_all_claims gs t hyps :
    star graph_step init_graph_state t gs ->
    safe input_source (flat_map inputs_of t) ->
    (forall c s,
        In (s, c) hyps ->
        eventually (will_step graph_step (safe input_source))
          (fun '(gs', t') => interp_claim s c (outputs_at gs' t' s)) (gs, t)) ->
    eventually (will_step graph_step (safe input_source))
      (fun '(gs', t') => forall c s, In (s, c) hyps -> interp_claim s c (outputs_at gs' t' s)) (gs, t).
  Proof.
    intros Hreach Hsafe Hev. eapply eventually_weaken.
    - apply eventually_will_step_annotate.
      apply eventually_will_step_Forall with
        (Ps := map (fun '(s, c) '(gs', t') =>
                      star graph_step init_graph_state t' gs' /\
                        (safe input_source (flat_map inputs_of t') ->
                         interp_claim s c (outputs_at gs' t' s)))
                 hyps).
      + apply Forall_map, Forall_forall. intros [s c] _ gs1 gs2 e t0 (Hstar & HP) Hstep. split.
        * eapply star_step; eassumption.
        * intros Hsafe'. eapply interp_claim_mono.
          -- apply HP. eapply safe_mono; [ exact Hsafe' | apply submultiset_app_l ].
          -- eapply outputs_at_mono. eassumption.
          -- apply graph_is_safe; [ eapply star_step; eassumption | exact Hsafe' ].
      + apply Forall_map, Forall_forall. intros [s c] Hin. eapply eventually_weaken.
        * apply eventually_will_step_annotate. apply Hev. exact Hin.
        * intros [gs' t'] ((tr & Hstar & -> & _) & HP). split.
          -- eapply star_app; eassumption.
          -- intros _. exact HP.
    - intros [gs' t'] ((tr & _ & -> & Hsafe') & Hall) c s Hin.
      apply Forall_map in Hall. rewrite Forall_forall in Hall. apply (Hall (s, c) Hin). auto.
  Qed.

  Lemma graph_sat_sound gs t loc P :
    star graph_step init_graph_state t gs ->
    safe input_source (flat_map inputs_of t) ->
    graph_sat (flat_map inputs_of t) (loc, P) ->
    eventually (will_step graph_step (safe input_source))
      (fun '(gs', t') => interp_claim loc P (outputs_at gs' t' loc)) (gs, t).
  Proof.
    intros Hreach Hsafe Hsat. remember (loc, P) as sc eqn:Esc. revert loc P Esc.
    induction Hsat; intros loc P ->.
    - apply eventually_done. destruct loc; cbn [input_claims] in H.
      + eapply interp_claim_mono; [ eassumption | apply submultiset_nil_l | ].
        apply graph_is_safe; assumption.
      + assumption.
    - cbv [combines_at_src] in H. fwd. eapply eventually_trans.
      + apply eventually_will_step_annotate. apply eventually_all_claims; [ assumption .. | ].
        intros c' s Hin. rewrite Forall_forall in H1. eapply H1; [ exact Hin | reflexivity ].
      + intros [gs' t'] ((tr & Hstar & -> & Hsafe') & Hgs).
        apply step_sat_sound.
        * eapply star_app; eassumption.
        * auto.
        * eapply combines_sound; [ eassumption | | exact Hgs ].
          intros n'. apply graph_is_safe; [ eapply star_app; eassumption | auto ].
  Qed.

  Lemma step_sat_complete gs t e gs' dst P :
    star graph_step init_graph_state t gs ->
    safe input_source (flat_map inputs_of t) ->
    graph_step gs e gs' ->
    interp_claim (node_source dst) P (outputs_at gs' (e :: t) (node_source dst)) ->
    outputs_at gs' (e :: t) (node_source dst) = outputs_at gs t (node_source dst) \/
      exists hyps,
        (forall c s, In (s, c) hyps -> interp_claim s c (outputs_at gs t s)) /\
          combines dst hyps P.
  Proof.
    intros Hreach Hsafe Hstep HP. invert Hstep.
    - left. reflexivity.
    - cbv [gns_run] in H. fwd. rewrite outputs_at_forward_to, outputs_at_put_node in *.
      destr (eqb (node_source dst) (node_source n)); [ invert E | left; reflexivity ].
      right. apply combines_complete.
      + intros. apply graph_is_safe; assumption.
      + eapply npred_transf_mono_inc.
        * apply npred_transf_complete with (st := st').
          -- eapply star_step; [ eapply node_steps_of_graph_steps_init; eassumption | eassumption ].
          -- apply (graph_inputs_safe _ t (node_destn n)); assumption.
          -- exact HP.
        * exists (outputs_at gs t). split; [ | reflexivity ]. intros. apply graph_is_safe; assumption.
        * eapply submultiset_perm_r; [ | apply submultiset_app_r ].
          symmetry. apply messages_conserved. assumption.
    - left. cbv [gns_receive gns_run] in H. fwd. rewrite outputs_at_put_node.
      destr (eqb (node_source dst) (node_source n)); [ invert E | ]; reflexivity.
    - left. reflexivity.
  Qed.

  Lemma graph_sat_mono inps inps' s P :
    graph_sat inps (s, P) ->
    submultiset inps inps' ->
    safe input_source inps' ->
    graph_sat inps' (s, P).
  Proof.
    intros Hsat Hsub Hsafe. eapply pftree.weaken_hyp; [ exact Hsat | ].
    intros [s' P'] HP'. destruct s'; cbn [input_claims] in *; [ assumption | ].
    eapply interp_claim_mono; eassumption.
  Qed.

  Lemma graph_sat_complete gs t dst P :
    star graph_step init_graph_state t gs ->
    safe input_source (flat_map inputs_of t) ->
    interp_claim dst P (outputs_at gs t dst) ->
    graph_sat (flat_map inputs_of t) (dst, P).
  Proof.
    intros Hreach. revert dst P. induction Hreach; intros dst P Hsafe HP.
    - apply pftree.leaf. destruct dst; assumption.
    - assert (Hsafe' : safe input_source (flat_map inputs_of t0)).
      { eapply safe_mono; [ exact Hsafe | apply submultiset_app_l ]. }
      destruct dst as [n|]; [ | apply pftree.leaf; assumption ].
      eapply graph_sat_mono; [ | apply submultiset_app_l | exact Hsafe ].
      destruct (step_sat_complete _ _ _ _ _ _ Hreach Hsafe' H HP) as [Heq | (hyps & Hhyps & Hcomb)].
      + apply IHHreach; [ assumption | ]. rewrite <- Heq. assumption.
      + eapply pftree.step.
        * cbv [combines_at_src]. eauto.
        * apply Forall_forall. intros [s c] Hin. apply IHHreach; [ assumption | ]. apply Hhyps. exact Hin.
  Qed.

  (*TODO this is basically suffices with npred_transf := fun P x => P x or sth*)
  Definition output_sat inputs P :=
    exists hyps,
      (forall c s, In (s, c) hyps -> graph_sat inputs (s, c)) /\
        forall ojs,
          (forall n, safe n (ojs n)) ->
          (forall c s, In (s, c) hyps -> interp_claim s c (ojs s)) ->
          P (inputs_of_outputs ojs output_destn).

  (*TODO this is basically preconditions_decompose with npred_transf := fun P x => P x or sth *)
  Definition admissible P :=
    (forall x y, P x -> Permutation x y -> P y) /\
      forall ojs,
        (forall n, safe n (ojs n)) ->
        P (inputs_of_outputs ojs output_destn) ->
        decomposes ojs output_destn P.

  Lemma output_sat_sound t gs P :
    star graph_step init_graph_state t gs ->
    safe input_source (flat_map inputs_of t) ->
    output_sat (flat_map inputs_of t) P ->
    eventually (will_step graph_step (safe input_source))
      (fun '(_, t') => exists outs', P outs' /\ Permutation outs' (flat_map outputs_of t'))
      (gs, t).
  Proof.
    intros Hreach Hsafe (hyps & Hhyps & Hsuff).
    eapply eventually_trans.
    { apply eventually_will_step_annotate. apply eventually_all_claims; [ assumption .. | ].
      intros c s Hin. apply graph_sat_sound; [ assumption | assumption | apply Hhyps; exact Hin ]. }
    intros [gs1 t1] ((tr1 & Hstar1 & -> & Hsafe1) & Hclaims).
    specialize (Hsafe1 Hsafe). eapply star_app in Hstar1; [ | exact Hreach ].
    eapply eventually_weaken.
    { apply eventually_will_step_annotate. apply (sent_msgs_eventually_received _ _ output_destn Hstar1). }
    intros [gs2 t2] ((tr2 & Hstar2 & -> & Hsafe2) & Hdrained). cbv beta iota.
    specialize (Hsafe2 Hsafe1). pose proof (fun n => outputs_at_mono_star _ (tr1 ++ t) _ _ n Hstar2) as Hmono.
    eapply star_app in Hstar2; [ | exact Hstar1 ].
    destruct (inputs_of_outputs_cut (outputs_at gs1 (tr1 ++ t)) (outputs_at gs2 (tr2 ++ tr1 ++ t))
                (flat_map outputs_of (tr2 ++ tr1 ++ t)) output_destn Hmono Hdrained)
      as (ojs & Hojs & Hperm).
    { eapply submultiset_perm_r; [ symmetry; apply (messages_conserved _ _ output_destn Hstar2) | ].
      apply submultiset_app_r. }
    exists (inputs_of_outputs ojs output_destn). split; [ | exact Hperm ].
    assert (Hsafe_ojs : forall n, safe n (ojs n)).
    { intros n. eapply safe_mono; [ apply graph_is_safe; eassumption | apply Hojs ]. }
    apply Hsuff; [ exact Hsafe_ojs | ].
    intros c s Hin. eapply interp_claim_mono; [ apply Hclaims; exact Hin | apply Hojs | apply Hsafe_ojs ].
  Qed.

  Lemma output_sat_complete t gs P :
    star graph_step init_graph_state t gs ->
    safe input_source (flat_map inputs_of t) ->
    admissible P ->
    P (flat_map outputs_of t) ->
    output_sat (flat_map inputs_of t) P.
  Proof.
    intros Hreach Hsafe (Hperm & Hdec) HP.
    destruct (inputs_of_outputs_cut (fun _ => []) (outputs_at gs t) (flat_map outputs_of t) output_destn)
      as (ojs & Hojs & Hojs_perm).
    - intros n. apply submultiset_nil_l.
    - cbv [inputs_of_outputs]. rewrite flat_map_all_nil by (intros; reflexivity). apply submultiset_nil_l.
    - eapply submultiset_perm_r; [ symmetry; apply (messages_conserved _ _ output_destn Hreach) | ].
      apply submultiset_app_r.
    - destruct (Hdec ojs) as (hyps & Hhyps & Hsuff).
      { intros n. eapply safe_mono; [ apply graph_is_safe; eassumption | apply Hojs ]. }
      { eapply Hperm; [ exact HP | symmetry; exact Hojs_perm ]. }
      exists hyps. split; [ | exact Hsuff ].
      intros c s Hin. apply graph_sat_complete with (gs := gs); try assumption.
      eapply interp_claim_mono; [ apply Hhyps; exact Hin | apply Hojs | ].
      apply graph_is_safe; assumption.
  Qed.

End __.
Arguments graph_node_state : clear implicits.
Arguments graph_label : clear implicits.
Arguments graph_state : clear implicits.
