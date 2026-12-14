From Stdlib Require Import List.
From coqutil Require Import Eqb Tactics Tactics.fwd.
From Datalog Require Import Map Datalog Pftree Node Smallstep Graph2WithIO IOGraph List Distributed Tactics FinTypeclass.
From coqutil Require Import Semantics.OmniSmallstepCombinators Map.Interface.

Import ListNotations.
Import node.

Section __.
  Context `{params : datalog_params}.
  Context (is_input : rel -> bool).
  Context (p : program).
  Context (Hmeta_rules : program.meta_rules_valid p).
  Context (Hp_good : Forall (fun R => is_input R = false) (program.concl_rels p)).

  Context {node : nodeT} {node_eqb : Eqb node} {node_eqb_ok : Eqb_ok node_eqb} {node_finite : Fin.Fin node}.

  #[local] Instance sender_label : sender_labelT := source.

  Context (graph_prog : node -> program).

  Local Abbreviation graph_senders := (Distributed.R_senders graph_prog is_input).
  Local Abbreviation distributed_step := (Distributed.distributed_step graph_prog is_input).
  Local Abbreviation initial_graph_state := (init_graph_state (fun _ => init)).
  Local Abbreviation distributed_sat := (distributed_sat graph_prog is_input).
  Local Abbreviation distributed_output_sat := (distributed_output_sat graph_prog is_input).

  Definition graph_prog_distributes_normal_rules (prog : program) :=
    forall r, In r prog.(program.rules) <-> exists n, In r (graph_prog n).(program.rules).

  Definition graph_prog_distributes_meta_rules (prog : program) :=
    forall mr,
      In mr prog.(program.meta_rules) ->
      forall n R,
        In R (meta_rule.concl_rels mr) ->
        In R (program.normal_concl_rels (graph_prog n)) ->
        In mr (graph_prog n).(program.meta_rules).

  Context (Hlayout_meta_incl :
            forall n mr, In mr (graph_prog n).(program.meta_rules) -> In mr p.(program.meta_rules)).

  Context (Hlayout_normal : graph_prog_distributes_normal_rules p).
  Context (Hlayout_meta : graph_prog_distributes_meta_rules p).

  Definition claim_holds_at_node inputs (c : claim) (n : node) :=
    exists hyps,
      program.interp_step (graph_prog n) c hyps /\
        Forall (program.interp p (knows_fact graph_senders inputs)) hyps.

  Definition claim_holds_at_source inputs (c : claim) (s : source) :=
    match s with
    | input_source => claim.interp input_source c inputs
    | node_source n => claim_holds_at_node inputs c n
    end.

  Lemma is_input_graph_senders R :
    is_input R = true ->
    graph_senders R = [input_source].
  Proof.
    cbv [graph_senders Fin.all]. simpl. intros H. rewrite H. f_equal.
    apply filter_eq_nil. intros s Hs. apply in_map_iff in Hs. fwd. simpl.
    rewrite_false (inb _ _); [reflexivity|].
    rewrite Forall_forall in Hp_good. intros H'. cbv [graph_prog_distributes_normal_rules] in Hlayout_normal.
    enough (is_input R = false) by congruence. apply Hp_good. Search program.concl_rels.
    apply program.normal_concl_rel_concl. cbv [program.normal_concl_rels] in H'.
    apply in_flat_map in H'. fwd.
    apply in_flat_map. eexists. split.
    { apply Hlayout_normal. eauto. }
    assumption.
  Qed.

  Lemma not_input_graph_senders R :
    is_input R = false ->
    exists ns, graph_senders R = map node_source ns.
  Proof.
    cbv [graph_senders Fin.all]. simpl. intros H. rewrite H, filter_map_swap. eauto.
  Qed.

  Definition inputs_ok inputs :=
    safe_output graph_senders input_source inputs /\
      Forall (fun f => is_input (message.rel f) = true) inputs.

  Lemma good_inputs inputs :
    Forall (fun f => is_input (message.rel f) = true) inputs ->
    program.good_input_set p (knows_fact graph_senders inputs).
  Proof.
    intros Hinputs. rewrite Forall_forall in Hinputs, Hp_good.
    cbv [program.good_input_set program.no_conflict]. ssplit.
    - intros nf Hnf Hin. apply Hinputs in Hnf. apply program.meta_concl_rel_concl, Hp_good in Hin.
      simpl in Hnf. congruence.
    - intros mf (num & (expected & Hexp & _) & _) Hin.
      pose proof Hin as Hnot_input. apply program.normal_concl_rel_concl, Hp_good in Hnot_input.
      cbv [program.normal_concl_rels] in Hin. apply in_flat_map in Hin. fwd.
      apply Hlayout_normal in Hinp0. fwd.
      eapply Forall2_In_l in Hexp.
      2: { apply Distributed.node_sends_concl_rels. apply in_flat_map. eauto. }
      fwd. apply Hinputs in Hexpp1. cbv [meta_fact.rel] in *. simpl in Hexpp1. congruence.
    - intros mf (_ & _ & _ & Hcons). exact Hcons.
  Qed.

  Lemma interp_input_source_knows_fact inputs c  :
    claim.interp input_source c inputs ->
    Forall (fun f => is_input (message.rel f) = true) inputs ->
    knows_fact graph_senders inputs c.
  Proof.
    intros H Hsafe. cbv [claim.interp] in H.
    assert (is_input (fact.rel c) = true).
    { rewrite Forall_forall in Hsafe. destruct c; simpl in H.
      - apply Hsafe in H. exact H.
      - apply claim.interp_meta in H. fwd. apply Hsafe in Hp0. exact Hp0. }
    eapply knows_fact_senders_ext; [eassumption|].
    symmetry. apply is_input_graph_senders. assumption.
  Qed.

  Lemma input_claims_claim_holds_at_source inputs src c :
    input_claims claim.interp inputs (src, c) ->
    claim_holds_at_source inputs c src.
  Proof.
    intros H. destruct src as [n | ]; cbn [input_claims claim_holds_at_source] in *.
    - exfalso. eapply claim.interp_nil. exact H.
    - assumption.
  Qed.

  Lemma claim_holds_at_node_pftree inputs f n :
    claim_holds_at_node inputs (fact.normal f) n ->
    program.interp p (knows_fact graph_senders inputs) (fact.normal f).
  Proof.
    intros H. cbv [claim_holds_at_node] in H. fwd. eapply pftree.step.
    { constructor. apply Exists_exists. invert Hp0. fwd. eexists. split; [|eassumption].
      apply Hlayout_normal. eauto. }
    assumption.
  Qed.

  Lemma claim_holds_at_source_pftree inputs f s :
    claim_holds_at_source inputs (fact.normal f) s ->
    program.interp p (knows_fact graph_senders inputs) (fact.normal f).
  Proof.
    cbv [claim_holds_at_source]. intros H. destruct s.
    - eapply claim_holds_at_node_pftree. eassumption.
    - apply pftree.leaf. assumption.
  Qed.

  Lemma hyp_rels_incl R n :
    In R (program.hyp_rels (graph_prog n)) ->
    In R (program.hyp_rels p).
  Proof.
    cbv [program.hyp_rels]. rewrite !in_app_iff, !in_flat_map. intros [H|H]; fwd.
    - left. eexists. split; [|eassumption]. apply Hlayout_normal. eauto.
    - right. eauto.
  Qed.

  Lemma derived_somewhere hyps nf :
    rule.one_step_derives (program.rules p) hyps nf <->
      exists n,
        rule.one_step_derives (program.rules (graph_prog n)) hyps nf.
  Proof.
    cbv [rule.one_step_derives]. setoid_rewrite Exists_exists. split; intros; fwd.
    - apply Hlayout_normal in Hp0p0. fwd. do 2 eexists. split; [|eassumption]. eauto.
    - eexists. split; [|eassumption]. eexists. split; [|eassumption]. apply Hlayout_normal. eauto.
  Qed.

  Lemma meta_claims_ok inputs mf nf n :
    Forall (fun f => is_input (message.rel f) = true) inputs ->
    claim_holds_at_node inputs (fact.meta mf) n ->
    fact_pattern.matches (meta_fact.pattern mf) nf ->
    fset.contains mf.(meta_fact.set) nf.(normal_fact.args) <->
      claim_holds_at_node inputs (fact.normal nf) n.
  Proof.
    intros Hinps (hyps & Hstep & Hhyps) Hnf. invert Hstep.
    apply Exists_exists in H0. destruct H0 as (mr & Hmr & Hpat & Hset).
    rewrite Hset by assumption. clear Hset. rewrite List.Forall_map in Hhyps.
    assert (Hcons : Forall (fun mhyp => meta_fact.consistent_with mhyp
                       (fact.normal_subset (program.interp p (knows_fact graph_senders inputs)))) hyps0).
    { eapply Forall_impl; [exact Hhyps|]. intros mhyp Hmhyp.
      eapply program.valid_impl_honest; [exact Hmeta_rules | apply good_inputs; assumption | exact Hmhyp]. }
    cbv [rule.one_step_derives claim_holds_at_node]. split.
    - intros (hyps' & Hr & Himpl). exists hyps'. split.
      + constructor. assumption.
      + eapply Forall_impl; [exact Himpl|]. intros. eapply program.implied_by_mfs_sound; eassumption.
    - intros (hyps' & Hstep & Hhyps'). invert Hstep. exists hyps'. split; [assumption|].
      apply Exists_exists in H0. destruct H0 as (r & Hr & Hri).
      pose proof (Hmeta_rules mr r (Hlayout_meta_incl _ _ Hmr) (proj2 (Hlayout_normal r) ltac:(eauto))
                    _ _ _ _ Hpat Hri Hnf) as Hcov.
      eapply Forall_impl; [eapply Forall_and; [exact Hcov | exact Hhyps']|].
      intros f [Hc Hf]. eapply program.implied_by_mfs_complete; try eassumption.
      intros mhyp mf' Hin Hmf' Hpat'. apply meta_fact.eq_of_agree; [assumption|].
      eapply program.meta_facts_consistent; [apply good_inputs, Hinps | exact Hmeta_rules | | exact Hmf'].
      rewrite Forall_forall in Hhyps. auto.
  Qed.

  About knows_meta_fact.

  Lemma guaranteed_by_claims_sound hyps inputs f :
    Forall (fun f => is_input (message.rel f) = true) inputs ->
    Forall (fun src_c : source * claim => claim_holds_at_source inputs (snd src_c) (fst src_c)) hyps ->
    guaranteed_by_claims graph_prog is_input hyps f ->
    pftree (program.interp_step p) (knows_fact graph_senders inputs) f.
  Proof.
    intros Hinps Hhyps Hf. cbv [guaranteed_by_claims] in Hf. destruct f.
    { fwd. rewrite Forall_forall in Hhyps. specialize (Hhyps _ Hf). simpl in Hhyps.
      eapply claim_holds_at_source_pftree. eassumption. }
    fwd.
    assert (HR: graph_senders (meta_fact.rel m) = [] \/ graph_senders (meta_fact.rel m) <> []).
    { destruct (graph_senders _); simpl; auto. right. congruence. }
    destruct HR as [HR|HR].
    { apply pftree.leaf.
      apply knows_meta_fact_no_senders.
      - assumption.
      - eapply meta_fact.consistent_with_ext; [eassumption|]. simpl. intros. split; try contradiction.
        intros. fwd. rewrite HR in *. simpl in *. contradiction.
      - eapply Forall_impl; [eassumption|]. simpl. intros msg Hmsg H'. rewrite H' in Hmsg.
        cbv [graph_senders] in HR. simpl in HR. rewrite Hmsg in HR. discriminate HR. }
    apply neq_nil_iff_exists_in in HR. fwd. pose proof HR as Hx.
    rewrite Forall_forall in Hhyps. pose proof (fun s Hs => Hhyps (_, _) (Hfp0 s Hs)) as Hfp0'.
    clear Hhyps Hfp0 hyps. simpl in Hfp0'.
    apply Hfp0' in HR.
    cbv [claim_holds_at_source] in HR. destruct x as [n|].
    2: { apply pftree.leaf. eassert (fact.meta _ = _) as ->.
         2: { apply interp_input_source_knows_fact; eassumption. }
         f_equal. apply meta_fact.eq_of_agree; [reflexivity|].
         apply filter_In in Hx. fwd. intros nf Hm _.
         rewrite (Hfp1 nf Hm), meta_fact.contains_mk, is_input_graph_senders by assumption. split.
         - intros (s & [<-|[]] & Hin). split; [apply Hm | assumption].
         - intros (_ & Hin). exists input_source. simpl. auto. }
    cbv [claim_holds_at_node] in HR. fwd. invert HRp0. rename H0 into Hr. apply Exists_exists in Hr.
    destruct Hr as [r Hr]. fwd. apply Hlayout_meta_incl in Hrp0. eapply pftree.step. 2: eassumption.
    constructor. apply Exists_exists. eexists. split; [eassumption|].
    eapply program.meta_rule_interp_of_consistent; try eassumption. all: cycle -1.
    - apply List.Forall_map. eassumption.
    - apply good_inputs. eassumption.
    - cbv [meta_rule.interp] in Hrp1. simpl in Hrp1. fwd. assumption.
    - eapply meta_fact.consistent_with_ext; [exact Hfp1|]. clear Hfp1. simpl. intros nf Hnf.
      cbv [fact.normal_subset].
      pose proof meta_claims_ok as H''. specialize H'' with (1 := Hinps).
      split; intros H'.
      + fwd.
        destruct s.
        2: { apply filter_In in H'p0. simpl in H'p0. fwd. rewrite is_input_graph_senders in Hx by assumption.
             destruct Hx as [Hx|[]]. discriminate. }
        eapply claim_holds_at_node_pftree. rewrite <- H''.
        2: { apply Hfp0' with (s := node_source _). eassumption. }
        2: { simpl. assumption. }
        simpl. apply meta_fact.contains_to_canonical_set. split; [|assumption].
        destruct Hnf. assumption.
      + invert H'.
        { simpl in H. cbv [knows_normal_fact] in H. rewrite Forall_forall in Hinps.
          specialize (Hinps _ H). simpl in Hinps. rewrite is_input_graph_senders in Hx.
          2: { cbv [fact_pattern.matches] in Hnf. simpl in Hnf. fwd. simpl.
               replace (fact_pattern.rel (meta_fact.pattern m)) with (meta_fact.rel m) in * by (destruct m; reflexivity).
               rewrite Hnfp0. assumption. }
          destruct Hx as [Hx|[]]. discriminate. }
        invert H. apply Exists_exists in H2. fwd. apply Hlayout_normal in H2p0. fwd.
        exists (node_source n0).
        assert (Hn0: In (node_source n0) (graph_senders (meta_fact.rel m))).
        { eapply Distributed.node_sends_concl_rels, program.rule_normal_concl_rel_in; [eassumption|].
          destruct Hnf as [Hrel _]. cbv [meta_fact.rel]. rewrite Hrel.
          eapply rule.interp_concl_relname_in. eassumption. }
        split; [assumption|].
        apply Hfp0' in Hn0. simpl in Hn0. eapply H'' in Hn0.
        2: { simpl. eassumption. }
        eassert (claim_holds_at_node _ _ _) as H'.
        2: { apply Hn0 in H'. cbv [meta_fact.matches] in H'. simpl in H'.
             apply meta_fact.contains_to_canonical_set in H'. fwd. assumption. }
        cbv [claim_holds_at_node]. eexists. split.
        { constructor. apply Exists_exists. eauto. }
        assumption.
  Qed.

  Lemma combines_at_src_sound inputs c src hyps :
    Forall (fun f => is_input (message.rel f) = true) inputs ->
    combines_at_src (combines graph_prog is_input) (src, c) hyps ->
    Forall (fun src_c : source * claim => claim_holds_at_source inputs (snd src_c) (fst src_c)) hyps ->
    claim_holds_at_source inputs c src.
  Proof.
    intros Hinps H Hhyps. cbv [combines_at_src] in H. fwd. simpl.
    cbv [claim_holds_at_node]. cbv [combines] in Hp1. fwd. eexists. split; [eassumption|].
    eapply Forall_impl.
    { apply Forall_and; [exact Hp1p1|]. eapply program.interp_step_hyp_relname_in. eassumption. }
    simpl. intros. fwd. eapply guaranteed_by_claims_sound; eassumption.
  Qed.

  Lemma layout_sound inputs src c :
    Forall (fun f => is_input (message.rel f) = true) inputs ->
    distributed_sat inputs (src, c) ->
    claim_holds_at_source inputs c src.
  Proof.
    intros Hinputs.
    remember (src, c) as src_c.
    replace src with (fst src_c) by (subst; reflexivity).
    replace c with (snd src_c) by (subst; reflexivity).
    clear src c Heqsrc_c.
    induction 1.
    - destruct x as [src c]. simpl. apply input_claims_claim_holds_at_source; assumption.
    - destruct x as [src c]. simpl. eapply combines_at_src_sound; eassumption.
  Qed.

  Lemma layout_sound_out inputs f :
    distributed_output_sat inputs (fun outs => knows_fact graph_senders outs f) ->
    program.interp p (knows_fact graph_senders inputs) f.
  Proof. Abort.

  (*satisfying a fact, as opposed to satisfying a claim*)
  Definition distributed_sat_fact inputs f :=
    exists cs,
      Forall (distributed_sat inputs) cs /\
        guaranteed_by_claims graph_prog is_input cs f.

  Lemma distr_sat_input inputs f :
    Forall (fun f => is_input (message.rel f) = true) inputs ->
    knows_fact graph_senders inputs f ->
    distributed_sat_fact inputs f.
  Proof.
    intros Hinps Hf. destruct (is_input (fact.rel f)) eqn:E.
    - eexists [(input_source, _)]. split.
      + repeat constructor. simpl. cbv [claim.interp]. eapply knows_fact_senders_ext; [eassumption|].
        apply is_input_graph_senders. assumption.
      + apply guaranteed_by_sole_sender. apply is_input_graph_senders. assumption.
    - exists []. split; [constructor|]. rewrite Forall_forall in Hinps.
      destruct f as [nf|mf]; simpl in *.
      + exfalso. apply Hinps in Hf. simpl in Hf. congruence.
      + cbv [meta_fact.rel] in E. exists (fun _ => []). split.
        * intros s Hs. exfalso. apply knows_meta_fact_done_from_senders in Hf.
          rewrite Forall_forall in Hf. apply Hf in Hs. fwd. apply Hinps in Hs. simpl in Hs. congruence.
        * destruct Hf as (_ & _ & _ & Hcons). eapply meta_fact.consistent_with_ext; [exact Hcons|].
          intros nf (Hrel & _). split.
          -- intros Hin. exfalso. apply Hinps in Hin. simpl in Hin. congruence.
          -- intros (_ & _ & []).
  Qed.

  Lemma distr_sat_of_distr_sat_fact inputs hyps n f :
    Forall (distributed_sat_fact inputs) hyps ->
    program.interp_step (graph_prog n) f hyps ->
    distributed_sat inputs (node_source n, f).
  Proof.
    intros Hhyps Hstep. cbv [distributed_sat_fact] in Hhyps. apply Forall_exists_r_Forall2 in Hhyps.
    fwd. eapply pftree.step with (l := concat ys).
    - cbv [combines_at_src]. do 2 eexists. split; [reflexivity|]. cbv [combines]. eexists.
      split; [eassumption|]. apply Forall2_forget_r in Hhyps. eapply Forall_impl; [eassumption|].
      simpl. intros. fwd. eapply guaranteed_by_claims_incl; [eassumption|]. apply incl_concat_r. assumption.
    - apply Forall_concat. apply Forall2_forget_l in Hhyps. eapply Forall_impl; [eassumption|].
      simpl. intros. fwd. assumption.
  Qed.

  Lemma guaranteed_by_claims_complete inputs hyps f :
    Forall (distributed_sat_fact inputs) hyps ->
    program.interp_step p f hyps ->
    distributed_sat_fact inputs f.
  Proof.
    intros Hhyps Hstep. cbv [distributed_sat_fact]. destruct f as [nf|mf].
    - invert Hstep. fwd. apply Hlayout_normal in H0p0. fwd. exists [(node_source n, fact.normal nf)]. split.
      + constructor; [|constructor]. eapply distr_sat_of_distr_sat_fact; try eassumption.
        constructor. eauto.
      + simpl. eauto.
    - invert Hstep. fwd. rename x into r.
      pose proof not_input_graph_senders as Hsenders. especialize Hsenders.
      { rewrite Forall_forall in Hp_good. apply Hp_good.
        eapply program.meta_rule_concl_rel_in (*TODO is this lemma worth anything or should i delete it and its friends*); try eassumption.
        eapply meta_rule.interp_concl_relname_in. eassumption. }
      destruct Hsenders as [senders Hsenders].
      assert (Forall (fun n => exists vals, meta_rule.interp (program.rules (graph_prog n)) r (meta_fact.mk (meta_fact.pattern mf) vals) hyps0) senders) as Hcs.
      { apply Forall_forall. intros n Hn.
        assert (exists subset, forall x, In x subset <->
                                 In x (map.keys (meta_fact.set mf)) /\
                                   rule.one_step_derives (program.rules (graph_prog n)) hyps0
                                                         {| normal_fact.rel := meta_fact.rel mf;
                                                           normal_fact.args := x |})
        as [subset Hsubset].
        { apply filter_Prop. }
        exists subset.
        cbv [meta_rule.interp] in *. simpl. fwd.
        split; [eassumption|]. intros. rewrite meta_fact.contains_to_canonical_set.
        rewrite Hsubset. replace (normal_fact.mk _ _) with nf.
        2: { cbv [fact_pattern.matches] in H. fwd. cbv [meta_fact.rel]. rewrite Hp0. destruct nf; reflexivity. }
        split; intros; fwd; auto. cbv [fact_pattern.matches] in H. fwd. ssplit; auto.
        apply H0p1p1.
        { cbv [fact_pattern.matches]. auto. }
        eapply rule.one_step_derives_incl; [|eassumption].
        intros r' Hr'. apply Hlayout_normal. eauto. }
      apply Forall_exists_fun with (d := []) in Hcs. destruct Hcs as [vals_of Hcs].
      exists (map (fun n => (node_source n, fact.meta (meta_fact.mk (meta_fact.pattern mf) (vals_of n)))) senders).
      split.
      + apply List.Forall_map. rewrite Forall_forall in Hcs |- *. intros n Hn. specialize (Hcs _ Hn).
        eapply distr_sat_of_distr_sat_fact; [eassumption|]. constructor. apply Exists_exists.
        eexists. split; [|eassumption]. cbv [graph_prog_distributes_meta_rules] in Hlayout_meta.
        eapply Hlayout_meta; try eassumption.
        -- eapply meta_rule.interp_concl_relname_in. eassumption.
        -- eapply concl_rels_of_node_sends. cbv [meta_fact.rel]. simpl. cbv [meta_fact.rel] in Hsenders.
           rewrite Hsenders. apply in_map. assumption.
      + simpl. exists (fun src => match src with node_source n => vals_of n | input_source => [] end). split.
        -- intros s Hs. apply in_map_iff. rewrite Hsenders in Hs. apply in_map_iff in Hs. fwd. eauto.
        -- Print meta_rule.interp. Print meta_fact.consistent_with.
           eexists.
        Search (exists (_ : _ -> _), _).

      Definition claim_of (n : node) (s : list value) :=
        meta_fact.mk mf.(meta_fact.pattern) s.


    Print program.interp_step. Print rule.one_step_derives. Print meta_rule.interp.
    Definition meta_guaranteed_by_some_claims :
      program.interp_step p (fact.meta mf) hyps ->
      exists cs,
        guaranteed_by_claims R_senders is_input cs f

    Print Distributed.distributed_sat. Print graph_sat. Print combines. Print Print claim_holds_at_node.
    Print guaranteed_by_claims.
    (forall x, P x -> In x l) ->

    Lemma claims_exist f :



  Lemma layout_complete inputs f :
    Forall (fun f => is_input (message.rel f) = true) inputs ->
    program.interp p (knows_fact graph_senders inputs) f ->
    distributed_sat_fact inputs f.
  Proof.
    intros Hinps. induction 1.
    - apply distr_sat_input; assumption.
    - rename x into f.

      invert H.
      + fwd. simpl. apply Hlayout_normal in H2p0. fwd. cbv [distributed_sat_fact].
        eapply pftree.step.
        -- cbv [combines_at_src]. do 2 eexists. split; [reflexivity|].
           cbv [combines]. eexists. split.
           ++ constructor. apply Exists_exists. eauto.
           ++ Print guaranteed_by_claims.
           Print combines.
           simpl.

        Print combines.

      cbv [program.interp_step] in H.



  Lemma layout_complete inputs src c :
    Forall (fun f => is_input (message.rel f) = true) inputs ->
    claim_holds_at_source inputs c src ->
    distributed_sat inputs (src, c).
  Proof.
    intros Hinputs. intros Hc. cbv [claim_holds_at_source] in Hc.
    destruct src as [n|].
    2: { apply pftree.leaf. simpl. assumption. }
    cbv [claim_holds_at_node] in Hc. fwd.

    Fail fail.
  Abort.

  Lemma layout_complete_out inputs f :
    program.interp p (knows_fact graph_senders inputs) f ->
    distributed_output_sat inputs (fun outs => knows_fact graph_senders outs f).
  Proof.
    intros H.
  Abort.
End __.
