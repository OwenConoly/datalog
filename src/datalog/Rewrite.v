From Stdlib Require Import List.
From coqutil Require Import Eqb Datatypes.List Map.Interface Map.Properties.
From Datalog Require Import Datalog List Eqb Default FancyNotations Map MapInstances RelMap Monadish.
Import ListNotations.

#[local] Open Scope option_monad_scope.

Module io_spec.
  Section __.
    Context `{params : datalog_params}.
    Class io_spec := mk
      { inputs : list rel;
        outputs : list rel; }.
  End __.
End io_spec. Abbreviation io_spec := io_spec.io_spec.

Module impl_rule.
  Section __.
    Context `{params : datalog_params}.
    Record impl_rule := mk
      { concls : list clause;
        hyps : list clause; }.

    Definition all_exprvars r :=
      flat_map clause.vars r.(concls) ++ flat_map clause.vars r.(hyps).

    Definition hyp_rels r := map clause.rel r.(hyps).

    Definition concl_rels r := map clause.rel r.(concls).

    Definition used_rels {s : io_spec} (p : list impl_rule) :=
      s.(io_spec.outputs) ++ flat_map hyp_rels p.
  End __.

  Section varmap.
    Context `{params : datalog_params}.

    Definition subst {exprvar' : Type} (f : exprvar -> expr (_exprvar := exprvar')) (r : impl_rule) : impl_rule (_exprvar := exprvar') :=
      {| concls := map (clause_subst f) r.(concls);
        hyps := map (clause_subst f) r.(hyps) |}.

    Definition varmap {exprvar' : Type} (f : exprvar -> exprvar') := subst (fun x => expr.var (f x)).
  End varmap.
End impl_rule. Abbreviation impl_rule := impl_rule.impl_rule.

Module srel.
  Inductive srel : relT :=
  | eq
  | named (id : nat)
  | sharded (R : srel) (num_shards : nat) (which : list bool) (shard : list nat).

  Scheme Boolean Equality for srel.
  #[export] Instance eqb : Eqb srel := srel_beq.
  #[export] Instance eqb_ok : Eqb_ok eqb. Proof. eqb_ok. Admitted.
End srel. Export (hints) srel. Abbreviation srel := srel.srel.

Section NattifyExprvars.
  Context `{params : datalog_params}.

  Definition exprvar_table (r : impl_rule) : list exprvar :=
    dedup (impl_rule.all_exprvars r).

  Definition encode_rel (table : list exprvar) (v : exprvar) : nat :=
    unwrap_or (length table) (index_of v table).

  Definition nattify_rule_exprvars (r : impl_rule) :=
    impl_rule.varmap (encode_rel (exprvar_table r)) r.
End NattifyExprvars.

#[local] Existing Instance srel.

Module fn.
  Variant fn : fnT :=
  | add
  | mod
  | const (n : nat).

  Scheme Boolean Equality for fn.
  #[export] Instance eqb : Eqb fn := fn_beq.
  #[export] Instance eqb_ok : Eqb_ok eqb. Proof. eqb_ok. Qed.
End fn. Export (hints) fn. Abbreviation fn := fn.fn.

Module notations.
  Notation "'eq'" := srel.eq (in custom datalog_rel at level 0).
  Notation "n" := (fn.const n) (in custom datalog_fn at level 0, n bigint).
End notations.

#[local] Existing Instance fn.

#[local] Instance nat_var : exprvarT := nat.
#[global] Typeclasses Transparent nat_var.

Module arith.
  Inductive arith :=
  | var : nat -> arith
  | plus : arith -> arith -> arith
  | const : nat -> arith.
  Arguments arith : clear implicits.

  Fixpoint interp (substn : nat -> nat) (e : arith) :=
    match e with
    | var v => substn v
    | plus e1 e2 => interp substn e1 + interp substn e2
    | const c => c
    end.

  Fixpoint vars (e : arith) :=
    match e with
    | var v => [v]
    | plus a b => vars a ++ vars b
    | const _ => []
    end.
End arith. Abbreviation arith := arith.arith.

Module rewrite.
  Section __.
    Context `{params : datalog_params (_rel := srel) (rel_eqb := _) (rel_eqb_ok := _)
                         (_exprvar := nat_var) (var_eqb := _) (var_eqb_ok := _)
                         (_fn := fn) (fn_eqb := _) (fn_eqb_ok := _)}.
    Context {io : io_spec}.

    Variant rewrite :=
      | dead_elim
      | dup_elim (R : rel) (idxs : list nat)
      | shard (num_shards : nat) (idxs : rel -> option (list bool) (*bitmask: for each arg, to shard or not*))
      | inline (R : rel)
      | subst_eqs.

    Definition do_dup_elim (R : rel) (idxs : list nat) (r : impl_rule) : list impl_rule. Admitted.

    Definition find_inline (R : rel) (p : list impl_rule) : option (clause (*concl*) * list clause (*hyps*) * list impl_rule (*rest*)) :=
      let (with_Rs, without_Rs) := partition (fun r => inb R (impl_rule.concl_rels r)) p in
      '[with_R] <- with_Rs;;
      'false <- inb R (impl_rule.hyp_rels with_R);;
      let (with_Rs', without_Rs') := partition (fun c => eqb R c.(clause.rel)) with_R.(impl_rule.concls) in
      '[with_R'] <- with_Rs';;
      Some (with_R', with_R.(impl_rule.hyps),
          {| impl_rule.concls := without_Rs';
            impl_rule.hyps := with_R.(impl_rule.hyps); |}
            :: without_Rs).

    Definition do_inline_hyp (inline_concl : clause) (inline_hyps : list clause) (hyp : clause) (uniq_lbl : nat) : list (clause (exprvar := (nat * exprvar)%type)) :=
      let marked_hyp := clause_varmap (pair O) hyp in
      if eqb hyp.(clause.rel) inline_concl.(clause.rel) then
        let marked_inline_concl := clause_varmap (pair uniq_lbl) inline_concl in
        let marked_inline_hyps := map (clause_varmap (pair uniq_lbl)) inline_hyps in
        let eq_hyps := map2 (fun e1 e2 => {| clause.rel := srel.eq; clause.args := [e1; e2] |})
                         marked_hyp.(clause.args) marked_inline_concl.(clause.args) in
        marked_inline_hyps ++ eq_hyps
      else [marked_hyp].

    Definition do_inline_rule (inline_concl : clause) (inline_hyps : list clause) (r : impl_rule) : impl_rule (_exprvar := (nat * exprvar)%type) :=
      {| impl_rule.concls := map (clause_varmap (pair O)) r.(impl_rule.concls);
        impl_rule.hyps := flat_map (fun '(uniq_lbl, hyp) => do_inline_hyp inline_concl inline_hyps hyp uniq_lbl) (enumerate 1 r.(impl_rule.hyps)); |}.

    Definition do_inline R (p : list impl_rule) : option (list impl_rule) :=
      'Some (inline_concl, inline_hyps, rest) <- find_inline R p;;
      let inlined := map (do_inline_rule inline_concl inline_hyps) rest in
      Some (map nattify_rule_exprvars inlined).

    Definition sharded_exprs_of_clause (idxs : rel -> option (list bool)) (c : clause) : list expr :=
      match idxs c.(clause.rel) with
      | None => []
      | Some mask => select mask c.(clause.args)
      end.

    Definition sharded_exprs_of_rule (idxs : rel -> option (list bool)) (*which arguments of this relation to shard*) (r : impl_rule) : list expr :=
      let args := flat_map (sharded_exprs_of_clause idxs) (r.(impl_rule.concls) ++ r.(impl_rule.hyps)) in
      dedup args.

    Abbreviation expr_id := nat (only parsing).
    Abbreviation shard_id := nat (only parsing).
    Abbreviation shard_expr_var := nat (only parsing).
    Abbreviation shard_expr := arith (only parsing).

    (*expr id is index in expr_tbl*)
    Definition expr_id_to_shard (expr_tbl : list expr) : partial_map expr_id shard_expr :=
      map.of_list (map (fun i => (i, arith.var i)) (seq O (length expr_tbl))).

    (*TODO optimize it*)
    Definition optimize_shard_assignments (expr_tbl : list expr) (asmt : partial_map shard_id shard_expr) :=
      asmt.

    Definition vars_of_shards (pat : partial_map shard_id shard_expr) : list shard_expr_var :=
      dedup (flat_map arith.vars (values pat)).

    Definition substns (pat : partial_map expr_id shard_expr) (num_shards : nat) : list (partial_map expr_id shard_id) :=
      let vs := vars_of_shards pat in
      let substns := cartesian_prod (repeat (seq O num_shards) (length vs)) in
      map (fun substn => map.map_values (arith.interp (get_or_default (map.of_list (combine vs substn)))) pat) substns.

    Definition new_relname (num_shards : nat) (idxs : rel -> option (list bool)) (expr_to_shard : expr -> shard_id) (c : clause) : srel :=
      match idxs c.(clause.rel) with
      | None => c.(clause.rel)
      | Some mask =>
          let rel_idxs := map expr_to_shard (select mask c.(clause.args)) in
          srel.sharded c.(clause.rel) num_shards mask rel_idxs
      end.

    Definition index_rel_of_clause num_shards (idxs : rel -> option (list bool)) (expr_to_shard : expr -> shard_id) (c : clause) :=
      {| clause.rel := new_relname num_shards idxs expr_to_shard c;
        clause.args := c.(clause.args) |}.

    Definition index_rels_of_rule num_shards (idxs : rel -> option (list bool)) (expr_tbl : list expr) (expr_to_shard : expr -> shard_id) (r : impl_rule) :=
      {| impl_rule.concls := map (index_rel_of_clause num_shards idxs expr_to_shard) r.(impl_rule.concls);
        impl_rule.hyps :=
          map (index_rel_of_clause num_shards idxs expr_to_shard) r.(impl_rule.hyps) ++
          map (fun e =>
                 {| clause.rel := srel.eq;
                   clause.args := [expr.app fn.mod [e; expr.app (fn.const num_shards) []]; expr.app (fn.const (expr_to_shard e)) []] |})
          expr_tbl; |}.

    Definition apply_shard_pat (idxs : rel -> option (list bool)) (num_shards : nat) (expr_tbl : list expr) (shard_asmt : partial_map expr_id arith) (r : impl_rule) : list impl_rule :=
      map (fun shard_pat => index_rels_of_rule num_shards idxs expr_tbl (fun e => get_or_default shard_pat (unwrap_or_default (index_of e expr_tbl))) r) (substns shard_asmt num_shards).

    Definition do_shard_rule num_shards idxs r :=
      let expr_tbl := sharded_exprs_of_rule idxs r in
      let shard_asmt := expr_id_to_shard expr_tbl in
      let shard_asmt := optimize_shard_assignments expr_tbl shard_asmt in
      apply_shard_pat idxs num_shards expr_tbl shard_asmt r.

    Definition do_shard num_shards idxs :=
      flat_map (do_shard_rule num_shards idxs).

    Definition delete_unused (p : list impl_rule) :=
      let used := impl_rule.used_rels p in
      map
        (fun r => {| impl_rule.concls := filter (fun c => inb c.(clause.rel) used) r.(impl_rule.concls);
                 impl_rule.hyps := r.(impl_rule.hyps) |})
        p.

    Definition delete_headless (p : list impl_rule) :=
      filter (fun r => negb (is_nil r.(impl_rule.concls))) p.

    Definition do_dead_elim p := delete_headless (delete_unused p).

    Definition subst_in_rule (v : exprvar) (e : expr) :=
      impl_rule.subst (fun v' => if eqb v v' then e else expr.var v').

    Definition substn_of_hyp (c : clause) : option (exprvar * expr) :=
      'srel.eq <- c.(clause.rel);;
      '[arg1; arg2] <- c.(clause.args);;
      match arg1, arg2 with
      | expr.var v, _ => Some (v, arg2)
      | _, expr.var v => Some (v, arg1)
      | _, _ => None
      end.

    Definition subst_one_eq_in_rule (r : impl_rule) : option impl_rule :=
      let (eqs, other) := partition (fun c => is_Some (substn_of_hyp c)) r.(impl_rule.hyps) in
      'eq0 :: more_eqs <- eqs;;
      'Some (v, e) <- substn_of_hyp eq0;;
      Some (subst_in_rule v e
                          {| impl_rule.concls := r.(impl_rule.concls);
                            impl_rule.hyps := more_eqs ++ other; |}).

    Fixpoint iterate_at_most {A} (f : A -> option A) (n : nat) (x : A) :=
      match n with
      | O => x
      | S n' =>
          match f x with
          | None => x
          | Some x' => iterate_at_most f n' x'
          end
      end.

    Definition subst_eqs_in_rule r := iterate_at_most subst_one_eq_in_rule (length r.(impl_rule.hyps)) r.

    Definition subst_eqs_in_prog p := map subst_eqs_in_rule p.

    Definition interp (rewr : rewrite) : list impl_rule -> option (list impl_rule) :=
      match rewr with
      | dead_elim => fun p => Some (do_dead_elim p)
      | dup_elim R idxs => fun _ => None (*TODO*)
      | shard num_shards idxs => fun p => Some (do_shard num_shards idxs p)
      | inline R => do_inline R
      | subst_eqs => fun p => Some (subst_eqs_in_prog p)
      end.

    Definition apply (rewr : rewrite) p : list impl_rule := unwrap_or p (interp rewr p).

    Definition apply_list := fold_left (fun p rewr => apply rewr p).
  End __.
End rewrite. Abbreviation rewrite := rewrite.rewrite.

Module examples.
  Import notations.
  #[local] Instance no_agg : aggregatorT := Empty_set.
  #[local] Instance expr_map T : map.map expr T := assoc_list_map.map T.

  Declare Custom Entry impl_rule.
  Notation "impl_rule:( r )" := r (r custom impl_rule, format "'impl_rule:(' r ')'").
  Notation "cs :- hs" := {| impl_rule.concls := cs; impl_rule.hyps := hs |}
    (in custom impl_rule at level 1, cs custom datalog_clause_list, hs custom datalog_clause_list).

  Declare Custom Entry impl_rule_list.
  Notation "impl_rules:( rs )" := rs (rs custom impl_rule_list, format "'impl_rules:(' rs ')'").
  Notation "[ ]" := nil (in custom impl_rule_list, format "[ ]").
  Notation "[ x ; .. ; y ]" := (cons x .. (cons y nil) ..)
    (in custom impl_rule_list, x custom impl_rule, y custom impl_rule).

  Definition edge := srel.named 0.
  Definition path2 := srel.named 1.
  Definition path4 := srel.named 2.

  Section inline.
    #[local] Instance inline_io_spec : io_spec :=
    {| io_spec.inputs := [edge]; io_spec.outputs := [path4] |}.

    Definition inline_example : list impl_rule :=
      impl_rules:([ [ {path2}(#0, #2, {fn.add}(#3, #4)) ] :- [ {edge}(#0, #1, #3); {edge}(#1, #2, #4) ];
                    [ {path4}(#0, #2, {fn.add}(#3, #4)) ] :- [ {path2}(#0, #1, #3); {path2}(#1, #2, #4) ] ]).

    Definition the_inline := rewrite.apply_list [rewrite.inline path2; rewrite.dead_elim].

    Example use_the_inline :
      the_inline inline_example =
        impl_rules:([[{path4}(#1, #10, {fn.add}(#4, #12))]
                       :- [{edge}(#2, #0, #5); {edge}(#0, #3, #6); eq(#1, #2);
                           eq(#8, #3); eq(#4, {fn.add}(#5, #6)); {edge}(#9, #7, #13);
                           {edge}(#7, #11, #14); eq(#8, #9); eq(#10, #11);
                           eq(#12, {fn.add}(#13, #14))]]).
    Proof. reflexivity. Abort.

    Definition the_inline' := rewrite.apply_list [rewrite.inline path2; rewrite.dead_elim; rewrite.subst_eqs].

    Example use_the_inline' :
      the_inline' inline_example =
        impl_rules:([[{path4}(#2, #11, {fn.add}({fn.add}(#5, #6), {fn.add}(#13, #14)))]
                       :- [{edge}(#2, #0, #5); {edge}(#0, #9, #6); {edge}(#9, #7, #13);
                           {edge}(#7, #11, #14)]]).
    Proof. reflexivity. Qed.
  End inline.

  Section shard.
    #[local] Instance shard_io_spec : io_spec :=
    {| io_spec.inputs := [edge]; io_spec.outputs := [path2] |}.

    Definition shard_example : list impl_rule :=
      impl_rules:([ [ {path2}(#0, #2, {fn.add}(#3, #4)) ] :- [ {edge}(#0, #1, #3); {edge}(#1, #2, #4) ] ]).

    Definition shard_example_idxs := fun R => if eqb R edge then Some [true; true] else None.

    Definition the_shard := rewrite.apply_list [rewrite.shard 2 shard_example_idxs].

    Example use_shard :
      the_shard shard_example =
        impl_rules:([[{path2}(#0, #2, {fn.add}(#3, #4))]
                       :- [{srel.sharded edge 2 [true; true] [0; 0]}(#0, #1, #3);
                           {srel.sharded edge 2 [true; true] [0; 0]}(#1, #2, #4);
                           eq({fn.mod}(#0, 2()), 0()); eq({fn.mod}(#1, 2()), 0());
                           eq({fn.mod}(#2, 2()), 0())];
                     [{path2}(#0, #2, {fn.add}(#3, #4))]
                       :- [{srel.sharded edge 2 [true; true] [0; 0]}(#0, #1, #3);
                           {srel.sharded edge 2 [true; true] [0; 1]}(#1, #2, #4);
                           eq({fn.mod}(#0, 2()), 0()); eq({fn.mod}(#1, 2()), 0());
                           eq({fn.mod}(#2, 2()), 1())];
                     [{path2}(#0, #2, {fn.add}(#3, #4))]
                       :- [{srel.sharded edge 2 [true; true] [0; 1]}(#0, #1, #3);
                           {srel.sharded edge 2 [true; true] [1; 0]}(#1, #2, #4);
                           eq({fn.mod}(#0, 2()), 0()); eq({fn.mod}(#1, 2()), 1());
                           eq({fn.mod}(#2, 2()), 0())];
                     [{path2}(#0, #2, {fn.add}(#3, #4))]
                       :- [{srel.sharded edge 2 [true; true] [0; 1]}(#0, #1, #3);
                           {srel.sharded edge 2 [true; true] [1; 1]}(#1, #2, #4);
                           eq({fn.mod}(#0, 2()), 0()); eq({fn.mod}(#1, 2()), 1());
                           eq({fn.mod}(#2, 2()), 1())];
                     [{path2}(#0, #2, {fn.add}(#3, #4))]
                       :- [{srel.sharded edge 2 [true; true] [1; 0]}(#0, #1, #3);
                           {srel.sharded edge 2 [true; true] [0; 0]}(#1, #2, #4);
                           eq({fn.mod}(#0, 2()), 1()); eq({fn.mod}(#1, 2()), 0());
                           eq({fn.mod}(#2, 2()), 0())];
                     [{path2}(#0, #2, {fn.add}(#3, #4))]
                       :- [{srel.sharded edge 2 [true; true] [1; 0]}(#0, #1, #3);
                           {srel.sharded edge 2 [true; true] [0; 1]}(#1, #2, #4);
                           eq({fn.mod}(#0, 2()), 1()); eq({fn.mod}(#1, 2()), 0());
                           eq({fn.mod}(#2, 2()), 1())];
                     [{path2}(#0, #2, {fn.add}(#3, #4))]
                       :- [{srel.sharded edge 2 [true; true] [1; 1]}(#0, #1, #3);
                           {srel.sharded edge 2 [true; true] [1; 0]}(#1, #2, #4);
                           eq({fn.mod}(#0, 2()), 1()); eq({fn.mod}(#1, 2()), 1());
                           eq({fn.mod}(#2, 2()), 0())];
                     [{path2}(#0, #2, {fn.add}(#3, #4))]
                       :- [{srel.sharded edge 2 [true; true] [1; 1]}(#0, #1, #3);
                           {srel.sharded edge 2 [true; true] [1; 1]}(#1, #2, #4);
                           eq({fn.mod}(#0, 2()), 1()); eq({fn.mod}(#1, 2()), 1());
                           eq({fn.mod}(#2, 2()), 1())]]).
    Proof. vm_compute. reflexivity. Abort.
  End shard.
End examples.
