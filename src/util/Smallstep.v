(*worth comparing to https://compcert.org/doc/html/compcert.common.Smallstep.html*)
From Stdlib Require Import List Permutation RelationClasses.
From coqutil Require Import Semantics.OmniSmallstepCombinators.
From coqutil Require Import Tactics.fwd.
From Datalog Require Import Tactics List.
Import ListNotations.

Section star.
  Context {state event : Type} (trace := list event)
          (step : state -> event -> state -> Prop).
  Inductive star (s : state) : trace -> state -> Prop :=
  | star_refl :
    star s [] s
  | star_step t0 s' e s'' :
    star s t0 s' ->
    step s' e s'' ->
    star s (e :: t0) s''.
  Hint Constructors star : core.

  Lemma star_one s e s' : step s e s' -> star s [e] s'.
  Proof. eauto. Qed.

  Lemma star_nil s s' : star s [] s' -> s' = s.
  Proof. invert 1. reflexivity. Qed.

  Lemma star_app s1 t1 s2 t2 s3 :
    star s1 t1 s2 -> star s2 t2 s3 -> star s1 (t2 ++ t1) s3.
  Proof. induction 2; simpl; eauto. Qed.
End star.

Section io.
  Context {label message : Type}.

  Variant IO_event : Type :=
    | I_event : message -> IO_event
    | O_event : label -> list message -> IO_event.

  Definition inputs_of (e : IO_event) :=
    match e with I_event m => [m] | _ => [] end.

  Definition outputs_of (e : IO_event) :=
    match e with O_event _ outs => outs | _ => [] end.

  Definition labels_of (e : IO_event) :=
    match e with O_event lbl _ => [lbl] | _ => [] end.

  Lemma inputs_of_map_I_event (l : list message) :
    flat_map inputs_of (map I_event l) = l.
  Proof. induction l; cbn; congruence. Qed.

  Lemma inputs_of_map_O_event {A} (f : A -> label) (g : A -> list message) (l : list A) :
    flat_map inputs_of (map (fun x => O_event (f x) (g x)) l) = [].
  Proof. induction l; cbn; congruence. Qed.

  Lemma outputs_of_map_I_event (l : list message) :
    flat_map outputs_of (map I_event l) = [].
  Proof. induction l; cbn; congruence. Qed.

  Lemma outputs_of_map_O_event {A} (f : A -> label) (g : A -> list message) (l : list A) :
    flat_map outputs_of (map (fun x => O_event (f x) (g x)) l) = flat_map g l.
  Proof. induction l; cbn; congruence. Qed.
End io.

Arguments IO_event : clear implicits.

Definition translate_event {L M M'} (t : M' -> M) (ev : IO_event L M') : IO_event L M :=
  match ev with
  | I_event m' => I_event (t m')
  | O_event l ms' => O_event l (map t ms')
  end.

Definition translate_step {NS L M M'} (t : M' -> M)
  (step : NS -> IO_event L M -> NS -> Prop)
  : NS -> IO_event L M' -> NS -> Prop :=
  fun ns ev ns' => step ns (translate_event t ev) ns'.

Section step.
  Context {state label message : Type}.
  Context (step : state -> IO_event label message -> state -> Prop).
  Context (allowed : list message (*multiset*) -> Prop).
  Context (outputs_wf : list message -> Prop).

  Definition input_total :=
    forall s m, exists s', step s (I_event m) s'.

  Lemma star_recv :
    input_total ->
    forall (inputs : list message) (s : state),
      exists tr s', star step s tr s' /\ flat_map inputs_of tr = inputs.
  Proof.
    intros Htotal.
    induction inputs as [|m inputs IH]; intros s.
    - exists [], s. split; [constructor|reflexivity].
    - destruct (IH s) as (tr & s_mid & Hstar & Hinp).
      destruct (Htotal s_mid m) as (s' & Hstep).
      exists (I_event m :: tr), s'. split.
      + eapply star_step; [exact Hstar | exact Hstep].
      + cbn. f_equal. exact Hinp.
  Qed.

  Lemma star_recv_map :
    input_total ->
    forall (inputs : list message) (s : state),
      exists s', star step s (map I_event inputs) s'.
  Proof.
    intros Htotal.
    induction inputs as [|m inputs IH]; intros s.
    - exists s. constructor.
    - destruct (IH s) as (s_mid & Hstar).
      destruct (Htotal s_mid m) as (s' & Hstep).
      exists s'. cbn. eapply star_step; [exact Hstar | exact Hstep].
  Qed.

  (*some fairness condition: we can eventually take the step that we want.*)
  Definition will_step '(s, t) (P : state * list (IO_event label message) -> Prop) : Prop :=
    exists lbl,
    forall s' t',
      star step s t' s' ->
      allowed (flat_map inputs_of (t' ++ t)) ->
      P (s', t' ++ t) \/
        exists s'' outs,
          step s' (O_event lbl outs) s'' /\
            P (s'', O_event lbl outs :: t' ++ t).

  Lemma will_step_impl (P Q : state * list (IO_event label message) -> Prop) st :
    will_step st P ->
    (forall x, P x -> Q x) ->
    will_step st Q.
  Proof.
    destruct st as [s t]. intros [lbl H] HPQ. exists lbl.
    intros s' t' Hstar Hallow.
    destruct (H s' t' Hstar Hallow) as [HP | (s'' & outs & Hstep & HP)].
    - left. apply HPQ, HP.
    - right. exists s'', outs. split; [exact Hstep | apply HPQ, HP].
  Qed.

  Definition reachable s t s' t' :=
    exists tr, star step s tr s' /\ t' = tr ++ t /\
            (allowed (flat_map inputs_of t) -> allowed (flat_map inputs_of t')).
  Hint Unfold reachable : core.

  Lemma reachable_refl s t : reachable s t s t.
  Proof. eauto using star_refl. Qed.

  Lemma reachable_trans s1 t1 s2 t2 s3 t3 :
    reachable s1 t1 s2 t2 -> reachable s2 t2 s3 t3 -> reachable s1 t1 s3 t3.
  Proof.
    cbv [reachable]. intros. fwd. eauto 10 using app_assoc, star_app.
  Qed.

  Lemma will_step_reach (s0 : state) (t0 : list (IO_event label message))
      (P : state * list (IO_event label message) -> Prop) :
    will_step (s0, t0) (fun '(s, t) => reachable s0 t0 s t -> P (s, t)) ->
    will_step (s0, t0) P.
  Proof.
    intros [lbl H]. exists lbl. intros s' t' Hstar Hallow.
    destruct (H s' t' Hstar Hallow) as [HP | (s'' & outs & Hstep & HP)].
    - eauto 10.
    - eauto 11 using star_step.
  Qed.

  (* [eventually]-analogue of [will_step_reach]: at every reached state the target
     may assume it is [reachable] from [(s0, t0)]. *)
  Lemma eventually_will_step_reach (s0 : state) (t0 : list (IO_event label message))
      (P : state * list (IO_event label message) -> Prop) :
    eventually will_step (fun '(s, t) => reachable s0 t0 s t -> P (s, t)) (s0, t0) ->
    eventually will_step P (s0, t0).
  Proof.
    intros Hev.
    enough (forall st, reachable s0 t0 (fst st) (snd st) ->
           eventually will_step (fun '(s, t) => reachable s0 t0 s t -> P (s, t)) st ->
           eventually will_step P st) as H.
    { apply (H (s0, t0)); [ apply reachable_refl | exact Hev ]. }
    clear Hev. intros st Hr Hev. revert Hr.
    induction Hev as [ [s' t'] HQ | [s' t'] ms Hcan Hmid IH ]; intros Hr; cbn [fst snd] in Hr.
    - apply eventually_done. apply HQ, Hr.
    - eapply eventually_step with (midset := fun mid => ms mid /\ reachable s0 t0 (fst mid) (snd mid)).
      + apply will_step_reach. eapply will_step_impl; [ exact Hcan | ].
        intros [s'' t''] Hm Hr2. cbn [fst snd]. split; [ exact Hm | eapply reachable_trans; eassumption ].
      + intros [s'' t''] [Hm Hr2]. apply IH; [ exact Hm | exact Hr2 ].
  Qed.

  Lemma eventually_will_step_annotate (P : state * list (IO_event label message) -> Prop) s0 t0 :
    eventually will_step P (s0, t0) ->
    eventually will_step (fun '(s, t) => reachable s0 t0 s t /\ P (s, t)) (s0, t0).
  Proof.
    intros Hev. apply eventually_will_step_reach.
    eapply eventually_weaken; eauto. intros. Tactics.destruct_one_pair. eauto.
  Qed.

  (*this is not used anywhere, but without it will_step is a bit weird, since it allows
    the good step to depend on the prior arbitrary sequence of steps.
    maybe we will want it later?*)
  Definition label_precise :=
    forall s lbl outs1 s1' outs2 s2',
      step s (O_event lbl outs1) s1' ->
      step s (O_event lbl outs2) s2' ->
      outs1 = outs2 /\ s1' = s2'.

  Lemma eventually_will_step_to_star :
    forall (P : state * list (IO_event label message) -> Prop) s t,
      allowed (flat_map inputs_of t) ->
      eventually will_step P (s, t) ->
      exists s' tr,
        star step s tr s' /\
        flat_map inputs_of tr = [] /\
        P (s', tr ++ t).
  Proof.
    intros P s0 t0 Hallow Hwill.
    remember (s0, t0) as st eqn:Est.
    revert s0 t0 Hallow Est.
    induction Hwill as [[s' t'] HP | [s' t'] midset Hcan Hmid IH];
      intros s0 t0 Hallow [= -> ->].
    - exists s0, []. split; [constructor|]. split; [reflexivity|exact HP].
    - destruct Hcan as [lbl Hcan].
      assert (Hallow0 : allowed (flat_map inputs_of ([] ++ t0))) by (cbn; exact Hallow).
      destruct (Hcan s0 [] (star_refl _ _) Hallow0)
        as [Hmid0 | (s'' & outs & Hstep & Hmidset)].
      + apply (IH (s0, [] ++ t0) Hmid0 s0 t0 Hallow eq_refl).
      + assert (Hallow' : allowed (flat_map inputs_of (O_event lbl outs :: t0))).
        { exact Hallow. }
        destruct (IH _ Hmidset s'' (O_event lbl outs :: t0) Hallow' eq_refl)
          as (s_final & tr & Hstar & Hinp & HP).
        exists s_final, (tr ++ [O_event lbl outs]). split.
        * eapply star_app; [apply star_one; exact Hstep | exact Hstar].
        * split.
          -- rewrite flat_map_app, Hinp. reflexivity.
          -- rewrite <- app_assoc. exact HP.
  Qed.

  Definition might_output start t output :=
    exists t' s',
      star step start t' s' /\
        flat_map inputs_of t' = [] /\
        In output (flat_map outputs_of (t' ++ t)).

  Definition produces (init : state) (inputs : list message) (output : message) : Prop :=
    exists t ns,
      star step init t ns /\
      flat_map inputs_of t = inputs /\
      In output (flat_map outputs_of t).

  Definition will_output start t (output : message) : Prop :=
    eventually will_step
      (fun '(_, t') => In output (flat_map outputs_of t'))
      (start, t).

  Lemma will_implies_might :
    forall s t o,
      allowed (flat_map inputs_of t) ->
      will_output s t o ->
      might_output s t o.
  Proof.
    intros s0 t0 o Hall Hwill.
    cbv [will_output] in Hwill.
    remember (s0, t0) as st eqn:Est.
    revert s0 t0 Hall Est.
    induction Hwill as [[s' t'] HP | [s' t'] midset Hcan Hmid IH];
      intros s0 t0 Hall [= -> ->].
    - exists [], s0. split; [constructor|].
      split; [reflexivity|exact HP].
    - cbv [will_step] in Hcan. destruct Hcan as [lbl Hcan].
      specialize (Hcan s0 [] (star_refl _ _)).
      cbn in Hcan. specialize (Hcan Hall).
      destruct Hcan as [Hmid0 | (s'' & outs & Hstep & Hmidset)].
      + apply (IH (s0, t0) Hmid0 s0 t0 Hall eq_refl).
      + assert (Hall' : allowed (flat_map inputs_of (O_event lbl outs :: t0))).
        { exact Hall. }
        destruct (IH _ Hmidset s'' (O_event lbl outs :: t0) Hall' eq_refl)
          as (t'' & s''' & Hstar'' & Hinp'' & Hout'').
        exists (t'' ++ [O_event lbl outs]), s'''. split.
        * eapply star_app; [apply star_one; exact Hstep | exact Hstar''].
        * split.
          -- rewrite flat_map_app, Hinp''. reflexivity.
          -- rewrite <- app_assoc. exact Hout''.
  Qed.

  Lemma will_output_step :
    forall s e s' t o,
      step s e s' ->
      will_output s t o ->
      will_output s' (e :: t) o.
  Proof.
    intros s e s' t o Hstep Hwill.
    cbv [will_output] in *.
    remember (s, t) as st eqn:Est.
    revert s e s' t Hstep Est.
    induction Hwill as [[s0 t0] HP | [s0 t0] midset Hcan Hmid IH];
      intros s_orig e_orig s_new t_orig Hstep [= -> ->].
    - apply eventually_done. cbn in HP |- *.
      apply in_or_app. right. exact HP.
    - destruct Hcan as [lbl Hcan].
      apply eventually_step_cps. exists lbl.
      intros s_d t_d Hstar_d Hallow_d.
      assert (Hstar_combined : star step s_orig (t_d ++ [e_orig]) s_d).
      { eapply star_app; [apply star_one; exact Hstep | exact Hstar_d]. }
      assert (Hallow_o : allowed (flat_map inputs_of ((t_d ++ [e_orig]) ++ t_orig))).
      { rewrite <- app_assoc. exact Hallow_d. }
      specialize (Hcan s_d (t_d ++ [e_orig]) Hstar_combined Hallow_o).
      destruct Hcan as [Hmid_left | (s'' & outs & Hstep_a & Hmidset)].
      + left. pose proof (Hmid _ Hmid_left) as Hev.
        rewrite <- app_assoc in Hev. exact Hev.
      + right. exists s'', outs. split; [exact Hstep_a|].
        pose proof (Hmid _ Hmidset) as Hev.
        rewrite <- app_assoc in Hev. exact Hev.
  Qed.

  Context (initial : state).

  Definition outputs_well_formed :=
    forall t s, star step initial t s -> outputs_wf (flat_map outputs_of t).

  Definition ev_stable (P : state * list (IO_event label message) -> Prop) : Prop :=
    forall s s' e t,
      P (s, t) ->
      step s e s' ->
      P (s', e :: t).

  Lemma ev_stable_star P s t s' t' :
    ev_stable P ->
    star step s t' s' ->
    P (s, t) ->
    P (s', t' ++ t).
  Proof.
    intros Hst Hstar Hinit. induction Hstar; auto.
    simpl. eapply Hst; eauto.
  Qed.

  Lemma ev_stable_ex_out (R : message -> Prop) :
    ev_stable (fun '(_, t') => exists o', R o' /\ In o' (flat_map outputs_of t')).
  Proof.
    intros s s' e t (o' & HR & Hin) Hstep. exists o'. split; [exact HR|].
    cbn [flat_map]. apply in_or_app. right. exact Hin.
  Qed.

  Lemma eventually_carry_stable_gen P Q st :
    ev_stable P ->
    P st ->
    eventually will_step Q st ->
    eventually will_step (fun x => P x /\ Q x) st.
  Proof.
    intros Hstable.
    intros HP Hev. revert HP.
    induction Hev as [[s0 t0] HQ | [s0 t0] midset Hstep Hnext IH]; intros HP.
    - apply eventually_done. split; [exact HP | exact HQ].
    - destruct Hstep as [lbl Hstep].
      apply eventually_step_cps. exists lbl.
      intros s' td Hstar_d Hallow_d.
      assert (HP' : P (s', td ++ t0)).
      { eapply ev_stable_star; [exact Hstable | exact Hstar_d | exact HP]. }
      specialize (Hstep s' td Hstar_d Hallow_d).
      destruct Hstep as [Hleft | (s'' & outs & Hst & Hright)].
      + left. apply (IH (s', td ++ t0) Hleft). exact HP'.
      + right. exists s'', outs. split; [exact Hst|].
        apply (IH (s'', O_event lbl outs :: td ++ t0) Hright).
        eapply Hstable; [exact HP' | exact Hst].
  Qed.

  Lemma eventually_will_step_advance Q s t s' t' :
    ev_stable Q ->
    star step s t' s' ->
    allowed (flat_map inputs_of (t' ++ t)) ->
    eventually will_step Q (s, t) ->
    eventually will_step Q (s', t' ++ t).
  Proof.
    intros Hstable Hstar Hallow Hev.
    destruct Hev as [HQ | midset Hstep Hnext].
    - apply eventually_done.
      eapply ev_stable_star; [exact Hstable | exact Hstar | exact HQ].
    - destruct Hstep as [lblQ HQstep].
      apply eventually_step_cps. exists lblQ.
      intros s'' sigma Hstar_sigma Hallow_sigma.
      assert (Hcomb : star step s (sigma ++ t') s'').
      { eapply star_app; [exact Hstar | exact Hstar_sigma]. }
      assert (Hallow_comb : allowed (flat_map inputs_of ((sigma ++ t') ++ t))).
      { rewrite <- app_assoc. exact Hallow_sigma. }
      specialize (HQstep s'' (sigma ++ t') Hcomb Hallow_comb).
      destruct HQstep as [Hleft | (s3 & outs & Hst & Hright)].
      + left. pose proof (Hnext _ Hleft) as Hev.
        rewrite <- app_assoc in Hev. exact Hev.
      + right. exists s3, outs. split; [exact Hst|].
        pose proof (Hnext _ Hright) as Hev.
        rewrite <- app_assoc in Hev. exact Hev.
  Qed.

  Lemma eventually_will_step_and P Q st :
    ev_stable P ->
    ev_stable Q ->
    eventually will_step P st ->
    eventually will_step Q st ->
    eventually will_step (fun x => P x /\ Q x) st.
  Proof.
    intros HsP HsQ HevP HevQ. revert HevQ.
    induction HevP as [[s0 t0] HP | [s0 t0] midset HstepP HnextP IHP]; intros HevQ.
    - apply eventually_carry_stable_gen; [exact HsP | exact HP | exact HevQ].
    - destruct HstepP as [lblP HstepP].
      apply eventually_step_cps. exists lblP.
      intros s' td Hstar_d Hallow_d.
      specialize (HstepP s' td Hstar_d Hallow_d).
      destruct HstepP as [Hleft | (s'' & outs & Hst & Hright)].
      + left. apply (IHP (s', td ++ t0) Hleft).
        eapply eventually_will_step_advance; eauto.
      + right. exists s'', outs. split; [exact Hst|].
        apply (IHP (s'', O_event lblP outs :: td ++ t0) Hright).
        eapply eventually_will_step_advance with (t' := _ :: _); eauto.
        econstructor; eauto.
  Qed.

  Lemma ev_stable_Forall Ps :
    Forall ev_stable Ps ->
    ev_stable (fun x => Forall (fun P => P x) Ps).
  Proof.
    intros H. cbv [ev_stable]. intros ? ? ? ? H' ?.
    eapply Forall_impl.
    { apply Forall_and; [exact H|exact H']. }
    simpl. intros. fwd. eauto.
  Qed.

  Hint Constructors eventually : core.
  Lemma eventually_will_step_Forall Ps st :
    Forall ev_stable Ps ->
    Forall (fun P => eventually will_step P st) Ps ->
    eventually will_step (fun x => Forall (fun P => P x) Ps) st.
  Proof.
    intros H1 H2. induction H1; invert H2.
    - auto.
    - eapply eventually_weaken.
      + eapply eventually_will_step_and; [| |eassumption|apply IHForall]; auto.
        apply ev_stable_Forall; auto.
      + simpl. intros. fwd. auto.
  Qed.

  (* Extract a concrete run realizing an [eventually will_step] goal: run the
     cooperative (empty) demon, so the committed steps become an input-free
     [star].  Generalizes [will_implies_might] to any trace predicate [Q]. *)
  Lemma will_step_extract (Q : list (IO_event label message) -> Prop) :
    forall s0 t0,
      allowed (flat_map inputs_of t0) ->
      eventually will_step (fun '(_, t) => Q t) (s0, t0) ->
      exists tf sf, star step s0 tf sf /\ flat_map inputs_of tf = [] /\ Q (tf ++ t0).
  Proof.
    intros s0 t0 Hall Hev.
    remember (s0, t0) as st eqn:Est.
    revert s0 t0 Hall Est.
    induction Hev as [[s' t'] HP | [s' t'] midset Hcan Hmid IH];
      intros s0 t0 Hall [= -> ->].
    - exists [], s0. split; [constructor|]. split; [reflexivity| exact HP].
    - cbv [will_step] in Hcan. destruct Hcan as [lbl Hcan].
      specialize (Hcan s0 [] (star_refl _ _)).
      cbn in Hcan. specialize (Hcan Hall).
      destruct Hcan as [Hmid0 | (s'' & outs & Hstep & Hmidset)].
      + apply (IH (s0, t0) Hmid0 s0 t0 Hall eq_refl).
      + assert (Hall' : allowed (flat_map inputs_of (O_event lbl outs :: t0))) by exact Hall.
        destruct (IH _ Hmidset s'' (O_event lbl outs :: t0) Hall' eq_refl)
          as (tf & sf & Hstarf & Hinpf & HQf).
        exists (tf ++ [O_event lbl outs]), sf. split.
        * eapply star_app; [apply star_one; exact Hstep | exact Hstarf].
        * split.
          -- rewrite flat_map_app, Hinpf. reflexivity.
          -- rewrite <- app_assoc. exact HQf.
  Qed.

  Context (D : list message -> message -> Prop).

  Definition sound :=
    forall t s,
      star step initial t s ->
      allowed (flat_map inputs_of t) ->
      forall output,
        In output (flat_map outputs_of t) ->
        D (flat_map inputs_of t) output.

  Definition complete_weak :=
    forall t s,
      star step initial t s ->
      allowed (flat_map inputs_of t) ->
      forall output,
        D (flat_map inputs_of t) output ->
        might_output s t output.

  Definition described_by_weak := sound /\ complete_weak.

End step.

Section weaken_allowed.
  Context {state label message : Type}.
  Context (step : state -> IO_event label message -> state -> Prop).

  Lemma will_step_weaken_allowed (allowed allowed' : list message -> Prop) st P :
    will_step step allowed st P ->
    (forall l, allowed' l -> allowed l) ->
    will_step step allowed' st P.
  Proof.
    destruct st as [s t]. intros [lbl H] Hweaken. exists lbl.
    intros s' t' Hstar Hallow. apply H; auto.
  Qed.

  Lemma eventually_will_step_weaken_allowed (allowed allowed' : list message -> Prop) P st :
    eventually (will_step step allowed) P st ->
    (forall l, allowed' l -> allowed l) ->
    eventually (will_step step allowed') P st.
  Proof.
    intros Hev Hweaken. induction Hev.
    - apply eventually_done. assumption.
    - eapply eventually_step; [ | eassumption ].
      eapply will_step_weaken_allowed; eassumption.
  Qed.
End weaken_allowed.

Section steps_corresp.
  Context {label1 label2 message : Type}.
  Context (allowed : list message -> Prop).
  Local Abbreviation IO_event1 := (IO_event label1 message).
  Local Abbreviation IO_event2 := (IO_event label2 message).

  Section steps.
    Context {state1 : Type}.
    Context (step1 : state1 -> IO_event1 -> state1 -> Prop).
    Context (initial1 : state1).

    Context {state2 : Type}.
    Context (step2 : state2 -> IO_event2 -> state2 -> Prop).
    Context (initial2 : state2).

    Definition steps_corresp_sound :=
      forall inps output,
        allowed inps ->
        produces step1 initial1 inps output ->
        produces step2 initial2 inps output.

    Context (R : state1 -> list IO_event1 -> state2 -> list IO_event2 -> Prop).
    Context (R_init : R initial1 [] initial2 []).
    Context (R_outputs_corresp :
              forall s1 t1 s2 t2,
                R s1 t1 s2 t2 ->
                incl (flat_map outputs_of t1) (flat_map outputs_of t2)).

    Definition weak_sim :=
      forall s1 t1 s1' s2 t2 e,
        R s1 t1 s2 t2 ->
        step1 s1 e s1' ->
        exists s2' t2',
          star step2 s2 t2' s2' /\
          flat_map inputs_of t2' = inputs_of e /\
          R s1' (e :: t1) s2' (t2' ++ t2).

    Definition will_step_sim :=
      forall s1 t1 s2 t2 P,
        R s1 t1 s2 t2 ->
        will_step step1 allowed (s1, t1) P ->
        eventually (will_step step2 allowed)
          (fun '(s2', t2') => exists s1' t1', R s1' t1' s2' t2' /\ P (s1', t1'))
          (s2, t2).

    Lemma weak_sim_lift :
      weak_sim ->
      forall t1 ns1,
        star step1 initial1 t1 ns1 ->
        exists t2 ns2,
          star step2 initial2 t2 ns2 /\
          flat_map inputs_of t2 = flat_map inputs_of t1 /\
          R ns1 t1 ns2 t2.
    Proof.
      intros Hws t1 ns1 Hstar1.
      induction Hstar1 as [ | t0 s' e s'' Hstar0 IH Hstep].
      - exists [], initial2. split; [constructor|]. split; [reflexivity | exact R_init].
      - destruct IH as (t2 & ns2 & Hstar2 & Hinpeq & HR).
        destruct (Hws s' t0 s'' ns2 t2 e HR Hstep) as (s2' & t2' & Hstar2' & Hinp' & HR').
        exists (t2' ++ t2), s2'.
        split; [eapply star_app; [exact Hstar2 | exact Hstar2']|].
        split.
        * rewrite flat_map_app, Hinp', Hinpeq. reflexivity.
        * exact HR'.
    Qed.

    Lemma weak_sim_correct :
      weak_sim ->
      steps_corresp_sound.
    Proof.
      intros Hws inps output _ Hprod1.
      destruct Hprod1 as (t1 & ns1 & Hstar1 & Hinp1 & Hout1).
      destruct (weak_sim_lift Hws t1 ns1 Hstar1)
        as (t2 & ns2 & Hstar2 & Hinpeq & HR).
      exists t2, ns2. split; [exact Hstar2|]. split.
      - rewrite Hinpeq. exact Hinp1.
      - exact (R_outputs_corresp _ _ _ _ HR output Hout1).
    Qed.

    Lemma sound_sound D :
      sound step2 allowed initial2 D ->
      steps_corresp_sound ->
      sound step1 allowed initial1 D.
    Proof.
      intros Hs2 Hcorresp t1 s1 Hstar1 Hall1 o Hout1.
      assert (Hprod1 : produces step1 initial1 (flat_map inputs_of t1) o).
      { exists t1, s1. split; [exact Hstar1|]. split; [reflexivity|exact Hout1]. }
      destruct (Hcorresp _ _ Hall1 Hprod1) as (t2 & s2 & Hstar2 & Hinp & Hout2).
      assert (Hall2 : allowed (flat_map inputs_of t2)) by (rewrite Hinp; exact Hall1).
      pose proof (Hs2 _ _ Hstar2 Hall2 _ Hout2) as HD.
      rewrite Hinp in HD. exact HD.
    Qed.

  End steps.
End steps_corresp.
