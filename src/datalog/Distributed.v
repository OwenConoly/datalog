From Stdlib Require Import List Lia Permutation.
From coqutil Require Import OmniSmallstepCombinators.
From Datalog Require Import Datalog Node Graph2WithIO IOGraph Smallstep List Eqb Tactics FinTypeclass.
From coqutil Require Import Tactics Tactics.fwd Eqb Map.Interface.
Import ListNotations.
Import node.

Section Distributed.
  Context `{params : datalog_params}.
  Context {node : nodeT} {node_eqb : Eqb node} {node_eqb_ok : Eqb_ok node_eqb} {node_finite : Fin.Fin node}.
  Context (graph_prog : node -> program).
  Context (Hmrv : forall n, program.meta_rules_valid (graph_prog n)).
  Context (is_input : rel -> bool).

  #[local] Instance sender_label : sender_labelT := source.

  Definition rel_forward (d : destn) (R : rel) : bool :=
    match d with
    | output_destn => true (*TODO: don't output everything*)
    | node_destn nd => inb R (program.hyp_rels (graph_prog nd))
    end.

  Definition forward (s : source) (d : destn) (f : message) :=
    rel_forward d (message.rel f).

  Definition sends (R : rel) (s : source) : bool :=
    match s with
    | input_source => is_input R
    | node_source n => inb R (program.normal_concl_rels (graph_prog n))
    end.

  Definition R_senders (R : rel) : list source := filter (sends R) (Fin.all _).

  Lemma node_sends_concl_rels k R :
    In R (program.normal_concl_rels (graph_prog k)) ->
    In (node_source k) (R_senders R).
  Proof. intros HR. apply filter_In. split; [ apply Fin.all_Full | apply inb_true_iff, HR ]. Qed.

  Lemma concl_rels_of_node_sends k R :
    In (node_source k) (R_senders R) ->
    In R (program.normal_concl_rels (graph_prog k)).
  Proof. intros H. apply filter_In in H. apply inb_true_iff, (proj2 H). Qed.

  Local Abbreviation nallowed := (node.safe_inputs R_senders).

  Lemma meta_locate pat ojs n cnt :
    (forall s, safe_output R_senders s (ojs s)) ->
    In (message.done_with pat n cnt) (flat_map ojs (Fin.all _)) ->
    In (message.done_with pat n cnt) (ojs n) /\ Existsn_le (message.matches pat) cnt (ojs n).
  Proof.
    intros HF Hin. apply in_flat_map in Hin. destruct Hin as (k & _ & Hin).
    destruct (HF k) as (Hall & _). specialize (Hall _ _ _ Hin). fwd. auto.
  Qed.

  Lemma no_R_matches_off_senders pat ojs n :
    (forall s, safe_output R_senders s (ojs s)) ->
    ~ In n (R_senders pat.(fact_pattern.rel)) ->
    Forall (fun f => ~ message.matches pat f) (ojs n).
  Proof.
    intros HF Hnin. apply Forall_forall. intros f Hf Hmatch. apply Hnin.
    destruct f as [nf |]; [| destruct Hmatch]. destruct (HF n) as (_ & Hsend).
    destruct Hmatch as (Hrel & _). rewrite Hrel. exact (Hsend _ Hf).
  Qed.

  Lemma allowed_of_outputs ojs :
    (forall s, safe_output R_senders s (ojs s)) -> nallowed (flat_map ojs (Fin.all _)).
  Proof.
    intros HF pat ems Hems.
    apply Existsn_le_flat_map_filter with (p := sends pat.(fact_pattern.rel)).
    - intros k _ Hk. apply no_R_matches_off_senders; [ assumption | ].
      intros Hin. apply filter_In in Hin. destruct Hin. congruence.
    - apply Existsn_le_flat_map. eapply Forall2_impl; [ exact Hems | ].
      intros k e Hin. eapply meta_locate in Hin; [ | eassumption ]. fwd. assumption.
  Qed.

  Lemma allowed_of_safe_inputs d inps :
    Graph2WithIO.safe_inputs forward (safe_output R_senders) d inps -> nallowed inps.
  Proof.
    intros (ojs & Hsafe & Hperm) pat ems Hems.
    eapply Existsn_le_perm; [ symmetry; exact Hperm | ].
    apply allowed_of_outputs with (ojs := fun s => filter (forward s d) (ojs s)).
    - intros s. eapply safe_output_mono; [ apply Hsafe | apply filter_submultiset ].
    - eapply Forall2_impl; [ exact Hems | ]. intros. eapply Permutation.Permutation_in; eassumption.
  Qed.

  Lemma In_R_senders R s : In s (R_senders R) <-> sends R s = true.
  Proof. cbv [R_senders]. rewrite filter_In. pose proof (Fin.all_Full s). tauto. Qed.

  Local Abbreviation decomposes := (decomposes forward claim.interp (safe_output R_senders)).

  Lemma sender_counts_of_inputs ojs d pat es :
    (forall s, safe_output R_senders s (ojs s)) ->
    Forall2 (fun s e => In (message.done_with pat s e) (inputs_of_outputs forward ojs d))
      (R_senders pat.(fact_pattern.rel)) es ->
    Existsn (message.matches pat) (list_sum es) (inputs_of_outputs forward ojs d) ->
    forall s,
      In s (R_senders pat.(fact_pattern.rel)) ->
      exists e,
        In (message.done_with pat s e) (ojs s) /\
          rel_forward d pat.(fact_pattern.rel) = true /\
          Existsn_ge (message.matches pat) e (ojs s).
  Proof.
    intros Hsafe Hdone Hnum.
    assert (Hsafef : forall s, safe_output R_senders s (filter (forward s d) (ojs s))).
    { intros s. eapply safe_output_mono; [ apply Hsafe | apply filter_submultiset ]. }
    assert (Hle : Forall2 (fun s e =>
                              In (message.done_with pat s e) (filter (forward s d) (ojs s)) /\
                                Existsn_le (message.matches pat) e (filter (forward s d) (ojs s)))
                    (R_senders pat.(fact_pattern.rel)) es).
    { eapply Forall2_impl; [ exact Hdone | ]. intros s e Hin.
      apply (meta_locate _ (fun s => filter (forward s d) (ojs s))); assumption. }
    assert (Hge : Forall2 (fun s e => Existsn_ge (message.matches pat) e (filter (forward s d) (ojs s)))
                    (R_senders pat.(fact_pattern.rel)) es).
    { apply Existsn_squeeze_flat_map_filter.
      - intros s _ Hs. apply (no_R_matches_off_senders _ (fun s => filter (forward s d) (ojs s))).
        + exact Hsafef.
        + rewrite In_R_senders. congruence.
      - exact Hnum.
      - eapply Forall2_impl; [ exact Hle | ]. intros s e [_ H]. exact H. }
    intros s Hs.
    destruct (Forall2_In_l _ _ _ _ (Forall2_and _ _ _ _ Hle Hge) Hs) as (e & _ & (Hin & _) & Hge_s).
    apply filter_In in Hin. destruct Hin as [Hin Hfw]. exists e. ssplit.
    - exact Hin.
    - exact Hfw.
    - eapply Existsn_ge_submultiset; [ exact Hge_s | apply filter_submultiset ].
  Qed.

  Lemma inputs_count_of_senders ojs d pat ns :
    (forall s, safe_output R_senders s (ojs s)) ->
    Forall2 (fun s n => rel_forward d pat.(fact_pattern.rel) = true /\
                          Existsn (message.matches pat) n (ojs s))
      (R_senders pat.(fact_pattern.rel)) ns ->
    Existsn (message.matches pat) (list_sum ns) (inputs_of_outputs forward ojs d).
  Proof.
    intros Hsafe Hns. apply Existsn_flat_map_filter with (p := sends pat.(fact_pattern.rel)).
    - intros s _ Hs. apply (no_R_matches_off_senders _ (fun s => filter (forward s d) (ojs s))).
      + intros s'. eapply safe_output_mono; [ apply Hsafe | apply filter_submultiset ].
      + rewrite In_R_senders. congruence.
    - apply Existsn_flat_map. eapply Forall2_impl; [ exact Hns | ]. intros s n [Hfw Hn].
      apply Existsn_filter; [ | exact Hn ]. intros [nf | ] Hm; [ | destruct Hm ].
      destruct Hm as [Hrel _]. cbv [forward]. cbn [message.rel]. rewrite <- Hrel. exact Hfw.
  Qed.

  Definition guaranteed_by_claims (hyps : list (source * claim)) (f : fact) :=
    match f with
    | fact.normal nf => exists s, In (s, fact.normal nf) hyps
    | fact.meta mf =>
        exists vals,
          (forall s,
              In s (R_senders (meta_fact.rel mf)) ->
              In (s, fact.meta (meta_fact.mk mf.(meta_fact.pattern) (vals s))) hyps) /\
            meta_fact.consistent_with mf
              (fun nf => exists s, In s (R_senders (meta_fact.rel mf)) /\ In nf.(normal_fact.args) (vals s))
    end.

  Lemma guaranteed_by_claims_incl hyps1 hyps2 h :
    guaranteed_by_claims hyps1 h ->
    incl hyps1 hyps2 ->
    guaranteed_by_claims hyps2 h.
  Proof.
    intros Hg Hincl. destruct h as [nf | mf]; cbn [guaranteed_by_claims] in *.
    - destruct Hg as (s & Hin). eauto.
    - destruct Hg as (vals & Hvals & Hcons). exists vals. split; [ | exact Hcons ].
      intros s Hs. apply Hincl, Hvals, Hs.
  Qed.

  Lemma guaranteed_by_sole_sender s f :
    R_senders (fact.rel f) = [s] ->
    guaranteed_by_claims [(s, f)] f.
  Proof.
    intros Hs. destruct f as [nf | mf]; cbn [guaranteed_by_claims fact.rel] in *.
    - exists s. left. reflexivity.
    - exists (fun _ => map.keys mf.(meta_fact.set)). rewrite Hs. split.
      + intros s' [<- | []]. left. rewrite meta_fact.mk_keys. reflexivity.
      + intros nf _. split.
        * intros Hin. exists s. split; [ left; reflexivity | exact Hin ].
        * intros (_ & _ & Hin). exact Hin.
  Qed.

  Lemma claims_Forall {A} ojs (Q : list (source * claim) -> A -> Prop) xs :
    (forall hyps1 hyps2 x, Q hyps1 x -> incl hyps1 hyps2 -> Q hyps2 x) ->
    Forall (fun x =>
              exists hyps,
                (forall c s, In (s, c) hyps -> claim.interp s c (ojs s)) /\ Q hyps x) xs ->
    exists hyps,
      (forall c s, In (s, c) hyps -> claim.interp s c (ojs s)) /\ Forall (Q hyps) xs.
  Proof.
    intros HQ. induction 1 as [ | x xs Hx _ IH ].
    - exists []. split; [ intros ? ? [] | constructor ].
    - destruct Hx as (hyps1 & Hhyps1 & HQ1). destruct IH as (hyps2 & Hhyps2 & HQ2).
      exists (hyps1 ++ hyps2). split.
      + intros c s Hin. apply in_app_iff in Hin. destruct Hin; auto.
      + constructor.
        * eapply HQ; [ exact HQ1 | apply incl_appl, incl_refl ].
        * eapply Forall_impl; [ exact HQ2 | ]. intros.
          eapply HQ; [ eassumption | apply incl_appr, incl_refl ].
  Qed.

  Lemma knows_fact_of_claims ojs d hyps h :
    (forall s, safe_output R_senders s (ojs s)) ->
    (forall c s, In (s, c) hyps -> claim.interp s c (ojs s)) ->
    rel_forward d (fact.rel h) = true ->
    guaranteed_by_claims hyps h ->
    knows_fact R_senders (inputs_of_outputs forward ojs d) h.
  Proof.
    intros Hsafe Hclaims Hfw Hg. destruct h as [nf | mf]; cbn [guaranteed_by_claims fact.rel] in *.
    - destruct Hg as (s & Hin). cbv [knows_fact knows_normal_fact].
      apply In_inputs_of_outputs. exists s. split; [ exact (Hclaims _ _ Hin) | exact Hfw ].
    - destruct Hg as (vals & Hvals & Hcons). cbv [meta_fact.rel] in *.
      assert (Hsend : forall s,
                 In s (R_senders mf.(meta_fact.pattern).(fact_pattern.rel)) ->
                 exists n,
                   In (message.done_with mf.(meta_fact.pattern) s n) (ojs s) /\
                     Existsn (message.matches mf.(meta_fact.pattern)) n (ojs s) /\
                     meta_fact.consistent_with (meta_fact.mk mf.(meta_fact.pattern) (vals s))
                       (knows_normal_fact (ojs s))).
      { intros s Hs. apply (claim.interp_meta s (meta_fact.mk mf.(meta_fact.pattern) (vals s))).
        apply Hclaims, Hvals, Hs. }
      pose proof (proj2 (Forall_forall _ _) Hsend) as Hns.
      apply Forall_exists_r_Forall2 in Hns. destruct Hns as (ns & Hns).
      exists (list_sum ns). ssplit.
      + exists ns. split; [ | reflexivity ].
        eapply Forall2_impl; [ exact Hns | ]. intros s n (Hin & _).
        apply In_inputs_of_outputs. eauto.
      + apply inputs_count_of_senders; [ exact Hsafe | ].
        eapply Forall2_impl; [ exact Hns | ]. intros s n (_ & Hn & _). split; assumption.
      + intros nf Hm. rewrite (Hcons nf Hm). cbv [knows_normal_fact]. rewrite In_inputs_of_outputs. split.
        * intros (s & Hs & Hin). destruct (Hsend s Hs) as (n & _ & _ & Hcons_s). exists s. split.
          -- apply (Hcons_s nf Hm). apply meta_fact.contains_mk. split; [ exact (proj2 Hm) | exact Hin ].
          -- destruct Hm as [Hrel _]. cbv [forward]. cbn [message.rel]. rewrite <- Hrel. exact Hfw.
        * intros (s & Hin & _).
          assert (Hs : In s (R_senders mf.(meta_fact.pattern).(fact_pattern.rel))).
          { eapply safe_output_sender; [ apply Hsafe | exact Hin | exact Hm ]. }
          destruct (Hsend s Hs) as (n & _ & _ & Hcons_s). exists s. split; [ exact Hs | ].
          apply (proj2 (Hcons_s nf Hm)), meta_fact.contains_mk in Hin. exact (proj2 Hin).
  Qed.

  Lemma claims_of_knows_fact ojs d h :
    (forall s, safe_output R_senders s (ojs s)) ->
    knows_fact R_senders (inputs_of_outputs forward ojs d) h ->
    exists hyps,
      (forall c s, In (s, c) hyps -> claim.interp s c (ojs s)) /\
        guaranteed_by_claims hyps h.
  Proof.
    intros Hsafe Hh. destruct h as [nf | mf].
    - cbv [knows_fact knows_normal_fact] in Hh. apply In_inputs_of_outputs in Hh.
      destruct Hh as (s & Hin & _). exists [(s, fact.normal nf)]. split.
      + intros c s' [Heq | []]. invert Heq. exact Hin.
      + exists s. left. reflexivity.
    - destruct Hh as (num & (es & Hdone & ->) & Hnum & Hcons). cbv [meta_fact.rel] in *.
      pose proof (sender_counts_of_inputs _ _ _ _ Hsafe Hdone Hnum) as Hsend.
      exists (map (fun s => (s, fact.meta (sent_meta_fact (ojs s) mf.(meta_fact.pattern))))
                (R_senders mf.(meta_fact.pattern).(fact_pattern.rel))).
      split.
      + intros c s Hin. apply in_map_iff in Hin. destruct Hin as (s' & Heq & Hs). invert Heq.
        destruct (Hsend s Hs) as (e & Hin & _ & Hge).
        apply interp_sent_meta_fact with (num := e); [ exact Hin | ].
        apply Existsn_of_ge_le; [ exact Hge | ]. eapply (proj1 (Hsafe s)). exact Hin.
      + exists (fun s => filter_map (normal_args_with mf.(meta_fact.pattern).(fact_pattern.rel)) (ojs s)).
        split.
        * intros s Hs. apply in_map_iff. exists s. split; [ reflexivity | exact Hs ].
        * intros nf Hm. rewrite (Hcons nf Hm). cbv [knows_normal_fact]. rewrite In_inputs_of_outputs. split.
          -- intros (s & Hin & _). exists s. split.
             ++ eapply safe_output_sender; [ apply Hsafe | exact Hin | exact Hm ].
             ++ apply (proj2 (sent_meta_fact_consistent _ _ nf Hm)), meta_fact.contains_mk in Hin.
                exact (proj2 Hin).
          -- intros (s & Hs & Hin). destruct (Hsend s Hs) as (_ & _ & Hfw & _). exists s. split.
             ++ apply (sent_meta_fact_consistent _ _ nf Hm). apply meta_fact.contains_mk.
                split; [ exact (proj2 Hm) | exact Hin ].
             ++ destruct Hm as [Hrel _]. cbv [forward]. cbn [message.rel]. rewrite <- Hrel. exact Hfw.
  Qed.

  Definition combines n hyps (P : claim) :=
    exists hs,
      program.interp_step (graph_prog n) P hs /\
        Forall (guaranteed_by_claims hyps) hs.

  Lemma can_claim_of_combines n hyps P ojs :
    combines n hyps P ->
    (forall s, safe_output R_senders s (ojs s)) ->
    (forall c s, In (s, c) hyps -> claim.interp s c (ojs s)) ->
    can_claim R_senders (graph_prog n) (inputs_of_outputs forward ojs (node_destn n)) P.
  Proof.
    intros (hs & Hstep & Hhs) Hsafe Hclaims. exists hs. split; [ exact Hstep | ].
    eapply Forall_impl.
    - apply Forall_and; [ exact Hhs | eapply program.interp_step_hyp_relname_in; eassumption ].
    - intros h (Hg & Hrel). eapply knows_fact_of_claims; try eassumption.
      cbv [rel_forward]. apply inb_true_iff. exact Hrel.
  Qed.

  Lemma combines_of_can_claim n ojs P :
    (forall s, safe_output R_senders s (ojs s)) ->
    can_claim R_senders (graph_prog n) (inputs_of_outputs forward ojs (node_destn n)) P ->
    exists hyps,
      (forall c s, In (s, c) hyps -> claim.interp s c (ojs s)) /\ combines n hyps P.
  Proof.
    intros Hsafe (hs & Hstep & Hhs).
    destruct (claims_Forall ojs guaranteed_by_claims hs) as (hyps & Hhyps & Hg).
    - intros. eapply guaranteed_by_claims_incl; eassumption.
    - eapply Forall_impl; [ exact Hhs | ]. intros. eapply claims_of_knows_fact; eassumption.
    - exists hyps. split; [ exact Hhyps | ]. exists hs. split; assumption.
  Qed.

  Lemma decomposes_knows_fact ojs h :
    (forall s, safe_output R_senders s (ojs s)) ->
    knows_fact R_senders (inputs_of_outputs forward ojs output_destn) h ->
    decomposes ojs output_destn (fun inps => knows_fact R_senders inps h).
  Proof.
    intros Hsafe Hh. destruct (claims_of_knows_fact _ _ _ Hsafe Hh) as (hyps & Hhyps & Hg).
    exists hyps. split; [ exact Hhyps | ]. intros ojs' Hsafe' Hclaims'.
    eapply knows_fact_of_claims; try eassumption. reflexivity.
  Qed.

  Definition distributed_sat :=
    graph_sat claim.interp combines.

  Definition distributed_step :=
    graph_step forward (fun n => step R_senders (graph_prog n) (node_source n)).

  Lemma distributed_sat_sound loc P t gs :
    star distributed_step (init_graph_state (fun _ => init)) t gs ->
    safe_output R_senders input_source (flat_map inputs_of t) ->
    distributed_sat (flat_map inputs_of t) (loc, P) ->
    eventually (will_step distributed_step (safe_output R_senders input_source)) (fun '(gs', t') => claim.interp loc P (outputs_at gs' t' loc)) (gs, t).
  Proof.
    intros. eapply graph_sat_sound with (npred_transf := fun n => can_claim R_senders (graph_prog n)); try eassumption.
    - intros n s m. eexists. apply input_step.
    - intros n. apply safe_output_mono.
    - intros n. split; intros; contradiction.
    - intros. eapply claim.interp_mono; eassumption.
    - intros. eapply safe_preserved; try eassumption.
      intros. apply node_sends_concl_rels. assumption.
    - intros. eapply eventually_will_step_weaken_allowed.
      + eapply can_claim_sound; try eassumption.
        * apply Hmrv.
        * eapply allowed_of_safe_inputs; eassumption.
      + apply allowed_of_safe_inputs.
    - intros * Hcomb ojs Hsafe Hclaims. eapply can_claim_of_combines; eassumption.
    - intros. cbv beta in *. eapply can_claim_mono_inc; try eassumption.
      eapply allowed_of_safe_inputs; eassumption.
  Qed.

  (*TODO package the hypotheses to Graph2WithIO in a record so that we don't repeatedly prove them (both here and in distributed_sat_sound, for example)*)
  Lemma distributed_sat_complete t gs loc P :
    star distributed_step (init_graph_state (fun _ => init)) t gs ->
    safe_output R_senders input_source (flat_map inputs_of t) ->
    claim.interp loc P (outputs_at gs t loc) ->
    distributed_sat (flat_map inputs_of t) (loc, P).
  Proof.
    intros. eapply graph_sat_complete with (npred_transf := fun n => can_claim R_senders (graph_prog n)); try eassumption.
    - intros n. apply safe_output_mono.
    - intros n. split; intros; contradiction.
    - intros. eapply claim.interp_mono; eassumption.
    - intros. cbv beta in *. eapply safe_preserved; try eassumption.
      intros. apply node_sends_concl_rels. assumption.
    - intros. cbv beta in *. eapply can_claim_complete; try eassumption.
      + apply Hmrv.
      + eapply allowed_of_safe_inputs; eassumption.
    - intros. apply combines_of_can_claim; assumption.
    - intros. cbv beta in *. eapply can_claim_mono_inc; try eassumption.
      eapply allowed_of_safe_inputs; eassumption.
  Qed.

  Definition distributed_output_sat :=
    output_sat forward claim.interp (safe_output R_senders) combines.

  Lemma distributed_output_sat_sound t gs f :
    star distributed_step (init_graph_state (fun _ => init)) t gs ->
    safe_output R_senders input_source (flat_map inputs_of t) ->
    distributed_output_sat (flat_map inputs_of t) (fun outs => knows_fact R_senders outs f) ->
    eventually (will_step distributed_step (safe_output R_senders input_source))
      (fun '(_, t') => knows_fact R_senders (flat_map outputs_of t') f)
      (gs, t).
  Proof.
    intros. eapply eventually_weaken.
    - eapply output_sat_sound with (npred_transf := fun n => can_claim R_senders (graph_prog n)); try eassumption.
      + intros n s m. eexists. apply input_step.
      + intros n. apply safe_output_mono.
      + intros n. split; intros; contradiction.
      + intros. eapply claim.interp_mono; eassumption.
      + intros. eapply safe_preserved; try eassumption.
        intros. apply node_sends_concl_rels. assumption.
      + intros. eapply eventually_will_step_weaken_allowed.
        * eapply can_claim_sound; try eassumption.
          -- apply Hmrv.
          -- eapply allowed_of_safe_inputs; eassumption.
        * apply allowed_of_safe_inputs.
      + intros * Hcomb ojs Hsafe Hclaims. eapply can_claim_of_combines; eassumption.
      + intros. cbv beta in *. eapply can_claim_mono_inc; try eassumption.
        eapply allowed_of_safe_inputs; eassumption.
    - intros [gs' t'] (outs' & Hk & Hperm). eapply knows_fact_perm; eassumption.
  Qed.

  Lemma distributed_output_sat_complete t gs f :
    star distributed_step (init_graph_state (fun _ => init)) t gs ->
    safe_output R_senders input_source (flat_map inputs_of t) ->
    knows_fact R_senders (flat_map outputs_of t) f ->
    distributed_output_sat (flat_map inputs_of t) (fun outs => knows_fact R_senders outs f).
  Proof.
    intros. eapply output_sat_complete with (npred_transf := fun n => can_claim R_senders (graph_prog n)); try eassumption.
    - intros n. apply safe_output_mono.
    - intros n. split; intros; contradiction.
    - intros. eapply claim.interp_mono; eassumption.
    - intros. cbv beta in *. eapply safe_preserved; try eassumption.
      intros. apply node_sends_concl_rels. assumption.
    - intros. cbv beta in *. eapply can_claim_complete; try eassumption.
      + apply Hmrv.
      + eapply allowed_of_safe_inputs; eassumption.
    - intros. apply combines_of_can_claim; assumption.
    - intros. cbv beta in *. eapply can_claim_mono_inc; try eassumption.
      eapply allowed_of_safe_inputs; eassumption.
    - split.
      + intros x y Hx Hperm. eapply knows_fact_perm; eassumption.
      + intros ojs Hsafe Hk. apply decomposes_knows_fact; assumption.
  Qed.

End Distributed.
