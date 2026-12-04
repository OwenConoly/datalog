From Stdlib Require Import Reals.Reals.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Lists.List.
From Stdlib Require Import micromega.Lia.
From Stdlib Require Import Logic.FunctionalExtensionality.
From Stdlib Require Import Program.Equality.

From ATL Require Import ATL Div Common Reshape.

From Datalog Require Import Datalog Tactics Blocks.

From coqutil Require Import Map.Interface Map.Properties Tactics Permutation Eqb.
From Datalog Require Import ATLToDatalogSemantics.

From Inferpad Require Import ATLPhoas TensorToResult.


Import ListNotations.


Set Default Goal Selector "!".

(*source language semantics*)
Print result_of_pATLexpr.
(*some property that valid source programs should probably (?) have*)
Print sound_sizeof.
Locate pZexpr.

(*target language syntax*)
Print blocks_prog.
(*target language semantics*)
Print blocks_prog.interp.

(*example source program*)
(* GEN [i < 10] (IZR i) *)
Check IZR. (*the inclusion Z -> R*)
Definition example_pATLexpr {var} : pATLexpr var 1 :=
  Gen (ZZ_of_nat 0) (ZZ_of_nat 10)
    (fun i => SIZR (ZVar i)).
(*TODO fill these in*)
#[local] Instance lrel : lrelT := nat.
#[local] Instance exprvar : exprvarT := nat.
(*should i be seperating these definitions into more variants like in the previous compiler?
cause everything in the language is purely defined as fn, so maybe it wouldn't work, but
having every fn term be uner the fn variant might be messy when it comes to interpreting them with return variables?? *)Variant fn : fnT :=
  fn_Add | fn_Sub | fn_Divf | fn_Divc | fn_Mul | fn_Mod | fn_Opp
  | fn_Lit (x : Z) | fn_Lt | fn_Le | fn_And | fn_Not | fn_Div | fn_Eq | fn_IZR.

#[local] Existing Instance fn.

Axiom (aggregator : aggregatorT).
Goal aggregatorT. (* Fail typeclasses eauto. *) Abort.
#[local] Existing Instance aggregator.


Definition var_of (var : Type) (t : type) : Type :=
  match t with
  | tZ => nat (*or exprvar, or something countably infinite...*)
  | tB => unit (*shouldn't matter what is here?*)
  | tensor_n n => var * nat (* this is what you meant by redefining var_of to tag with the depth right? *)
  end.

Section __.
Context {str_nat : map.map string nat} {str_nat_ok : map.ok str_nat}.

Definition ZBop_to_fn (op : Zbop) : fn :=
  match op with
  | ZTimes => fn_Mul
  | ZPlus => fn_Add
  | ZDivf => fn_Divf
  | ZDivc => fn_Divc
  | ZMinus => fn_Sub
  | ZMod => fn_Mod
end.

Inductive pZexpr' {var : Type} : Type :=
  | ZBop : Zbop -> pZexpr' -> pZexpr' -> pZexpr'
  | ZVar : var -> pZexpr'
  | ZLit : Z -> pZexpr'
  | Zopp : pZexpr' -> pZexpr'.
Arguments pZexpr' : clear implicits.


Fixpoint lower_pZexpr' (e : pZexpr' nat) : expr :=
  match e with
  | ZBop op x y => expr.app (ZBop_to_fn op) [lower_pZexpr' x; lower_pZexpr' y]
  | ZVar x => expr.var x
  | ZLit p => expr.app (fn_Lit p) []
  | Zopp x => expr.app fn_Opp [lower_pZexpr' x]
end.

Inductive pATL_Sexpr' {var : type -> Type} : Type :=
| Get : forall n : nat, var (tensor_n n) -> list (pZexpr' (var tZ)) -> pATL_Sexpr'
| SBop : Sbop -> pATL_Sexpr' -> pATL_Sexpr' -> pATL_Sexpr'
| SLit : Z -> pATL_Sexpr'.
Arguments pATL_Sexpr' : clear implicits.


Definition sbop_to_fn (o : Sbop) : fn :=
  match o with
  | Mul => fn_Mul
  | Add => fn_Add
  | Div => fn_Div
  | Sub => fn_Sub
end.

(*
Gen_{i = 0}^{i = 10}
     Let x := i in
     x * x
*)
Fixpoint lower_pSexpr' {var} (idxs0 : nat) (next_varname : exprvar) (e : pATL_Sexpr' (var_of var)) :
    expr (*value of expr*) *
    list clause (*hypotheses*) *
    exprvar (*next varname*) :=
  match e with
  (* when i tried to update Get with your suggestion to vr, it wouldn't take jus var, so then i made it a var of tensor_n, and then
  that required a for all n : nat, and so now get has an extra variable (??) of n?? *)
  | Get n (x, depth) idxs =>
    (expr.var next_varname,
            [{| clause.rel := block_rel.input x; clause.args := expr.var next_varname :: 
            map expr.var (seq 0 (Nat.min depth idxs0)) ++ map lower_pZexpr' idxs |}],
            S next_varname)
  | SBop o x y =>
    let '(e1, hyps1, next_varname) := lower_pSexpr' idxs0 next_varname x in
    let '(e2, hyps2, next_varname) := lower_pSexpr' idxs0 next_varname y in
    (expr.app (sbop_to_fn o) [e1; e2], (hyps1 ++ hyps2)%list, next_varname)
  | SLit x => (expr.app fn_IZR [expr.app (fn_Lit x) []], [], next_varname)
end.

(* this is to lower a pZexpr to a pZexpr' *)
Fixpoint lower_pZexpr {var : Type} (e : pZexpr var) : pZexpr' var :=
  match e with
  | ATLPhoas.ZBop op x y => ZBop op (lower_pZexpr x) (lower_pZexpr y)
  | ATLPhoas.ZVar x => ZVar x
  | ATLPhoas.ZZ0 => ZLit 0
  | ATLPhoas.ZZpos p => ZLit (Z.pos p)
  | ATLPhoas.ZZneg p => ZLit (Z.neg p)
  | ATLPhoas.ZZ_of_nat n => ZLit (Z.of_nat n)
  | ATLPhoas.ZZopp x => Zopp (lower_pZexpr x)
end.

Fixpoint eval_pZexpr_const {var} (e : pZexpr var) : Z :=
  match e with
  | ATLPhoas.ZBop o x y => interp_Zbop o (eval_pZexpr_const x) (eval_pZexpr_const y)
  | ATLPhoas.ZVar _ => Z0
  | ATLPhoas.ZZ0 => 0%Z
  | ATLPhoas.ZZpos p => Zpos p
  | ATLPhoas.ZZneg p => Zneg p
  | ATLPhoas.ZZ_of_nat n => Z.of_nat n
  | ATLPhoas.ZZopp x => (- eval_pZexpr_const x)%Z
  end.

Fixpoint expr_to_sexpr' {var} {n} (e : pATLexpr var n) : pATL_Sexpr' var :=
  match e with
  | ATLPhoas.SBop o x y =>
    let x' := expr_to_sexpr' x in
    let y' := expr_to_sexpr' y in
    SBop o x' y'
  | ATLPhoas.SIZR x => SLit (eval_pZexpr_const x)
  | ATLPhoas.Get x idxs =>
    match x with
      | Var y => Get _ y (map lower_pZexpr idxs)
      | _ => SLit 0
      end
  | _ => SLit 0
  end.

Inductive pBexpr' {var : Type} : Type :=
	| BAnd : pBexpr' -> pBexpr' -> pBexpr'
  | BBop : Bbop -> pZexpr' var -> pZexpr' var -> pBexpr'.
Arguments pBexpr' : clear implicits.

Fixpoint lower_pBexpr {var} (e : pBexpr (var)) : pBexpr' (var) :=
  match e with
  | ATLPhoas.BAnd x y => BAnd (lower_pBexpr x) (lower_pBexpr y)
  | ATLPhoas.BBop b x y => BBop b (lower_pZexpr x) (lower_pZexpr y)
end.

Fixpoint lower_pBexpr' (e : pBexpr' nat) : expr :=
  match e with
  | BAnd x y => expr.app fn_And [lower_pBexpr' x; lower_pBexpr' y]
  | BBop o x y =>
    match o with
    | BLt => expr.app fn_Lt [lower_pZexpr' x; lower_pZexpr' y]
    | BLe => expr.app fn_Le [lower_pZexpr' x; lower_pZexpr' y]
    | BEq => expr.app fn_Eq [lower_pZexpr' x; lower_pZexpr' y]
    end
end.

Inductive pATLexpr' { var : type -> Type } : nat -> Type :=
  | Gen : forall n : nat,
          pZexpr' (var tZ) ->
          pZexpr' (var tZ) ->
          (var tZ -> pATLexpr' n) -> pATLexpr' (ATLPhoas.S n)
  | Sum : forall n : nat,
          pZexpr' (var tZ) ->
          pZexpr' (var tZ) -> (var tZ -> pATLexpr' n) -> pATLexpr' n
  | Guard : forall n : nat,
            pBexpr' (var tZ) -> pATLexpr' n -> pATLexpr' n
  | Lbind : forall n m : nat,
            pATLexpr' n ->
            (var (tensor_n n) -> pATLexpr' m) -> pATLexpr' m
  | Concat : forall n : nat,
             pATLexpr' (ATLPhoas.S n) ->
             pATLexpr' (ATLPhoas.S n) -> pATLexpr' (ATLPhoas.S n)
  | Flatten : forall n : nat,
              pATLexpr' (ATLPhoas.S (ATLPhoas.S n)) ->
              pATLexpr' (ATLPhoas.S n)
  | Split : forall n : nat,
            pZexpr' (var tZ) ->
            pATLexpr' (ATLPhoas.S n) ->
            pATLexpr' (ATLPhoas.S (ATLPhoas.S n))
  | Transpose : forall n : nat,
                pATLexpr' (ATLPhoas.S (ATLPhoas.S n)) ->
                pATLexpr' (ATLPhoas.S (ATLPhoas.S n))
  | Truncr : forall n : nat,
             pZexpr' (var tZ) ->
             pATLexpr' (ATLPhoas.S n) -> pATLexpr' (ATLPhoas.S n)
  | Truncl : forall n : nat,
             pZexpr' (var tZ) ->
             pATLexpr' (ATLPhoas.S n) -> pATLexpr' (ATLPhoas.S n)
  | Padr : forall {n : nat},
           pZexpr' (var tZ) ->
           pATLexpr' (ATLPhoas.S n) -> pATLexpr' (ATLPhoas.S n)
  | Padl : forall {n : nat},
           pZexpr' (var tZ) ->
           pATLexpr' (ATLPhoas.S n) -> pATLexpr' (ATLPhoas.S n)
  | Scalar : pATL_Sexpr' var -> pATLexpr' 0
  .
Arguments pATLexpr' : clear implicits.

Fixpoint create_garbage (var : type -> Type) (n : nat) : pATLexpr' (var) n :=
  match n with
  | 0 => Scalar (SLit 0)
  | S n' => Gen _ (ZLit Z0) (ZLit Z0) (fun t => create_garbage var n')
end.

(* i tried fixing this, but like i don't know, its just messy and maybe something is wrong?? *)
Fixpoint lower_pATLexpr {var n} (e : pATLexpr (var) n) : pATLexpr' (var) n :=
  match e with
  | ATLPhoas.Gen lo hi body => Gen _ (lower_pZexpr lo) (lower_pZexpr hi) (fun x => (lower_pATLexpr (body x)))
  | ATLPhoas.Sum lo hi body => Sum _ (lower_pZexpr lo) (lower_pZexpr hi) (fun x => (lower_pATLexpr (body x)))
  | ATLPhoas.Guard b e1 => Guard _ (lower_pBexpr b) (lower_pATLexpr e1)
  | ATLPhoas.Lbind x f => Lbind _ _ (lower_pATLexpr x) (fun x => (lower_pATLexpr (f x)))
  | ATLPhoas.Concat x y => Concat _ (lower_pATLexpr x) (lower_pATLexpr y)
  | ATLPhoas.Flatten x => Flatten _ (lower_pATLexpr x)
  | ATLPhoas.Split k x => Split _ (lower_pZexpr k) (lower_pATLexpr x)
  | ATLPhoas.Transpose x => Transpose _ (lower_pATLexpr x)
  | ATLPhoas.Truncr k x => Truncr _ (lower_pZexpr k) (lower_pATLexpr x)
  | ATLPhoas.Truncl k x => Truncl _ (lower_pZexpr k) (lower_pATLexpr x)
  | ATLPhoas.Padr k x => Padr (lower_pZexpr k) (lower_pATLexpr x)
  | ATLPhoas.Padl k x => Padl (lower_pZexpr k) (lower_pATLexpr x)
  | @ATLPhoas.Var _ n0 x =>
    match n0 as m return var (tensor_n m) -> pATLexpr' var m with
      | O => fun x => Scalar (Get O x [])
      | S n' => fun _ => create_garbage var (S n')
      end x
  | ATLPhoas.Get _ _ | ATLPhoas.SBop _ _ _ | ATLPhoas.SIZR _ => Scalar (expr_to_sexpr' e)
end.

(* wrote this to translate a Zexpr into it's numerical value for some of the match cases with lower_pATLexpr' *)
Fixpoint eval_pZexpr'_total { var : Type } (e : pZexpr' var) : option Z :=
  match e with
  | ZBop o x y =>
    match eval_pZexpr'_total x, eval_pZexpr'_total y with
    | Some x', Some y' =>
      match o with
      | ZTimes => Some (x' * y')%Z
      | ZPlus => Some (x' + y')%Z
      | ZDivf => Some (Z.div x' y')
      | ZDivc => Some (Z.quot x' y')
      | ZMinus => Some (x' - y')%Z
      | ZMod => Some (Z.modulo x' y')
      end
    | _, _ => None
    end
  | ZVar x => None
  | ZLit x => Some x
  | Zopp x => option_map Z.opp (eval_pZexpr'_total x)
end.

(* var name explanation: f = function, e = expression, z = pZexpr', s = pSexpr' *)
Fixpoint get_block_size {var : type -> Type} 
    (z0 : var tZ) (t0 : forall k, var (tensor_n k))
    {n} (e : pATLexpr' var n) : list nat :=
  match e with
  | Gen n lo hi f =>
    match eval_pZexpr'_total hi, eval_pZexpr'_total lo with
    | Some hi', Some lo' => (Z.to_nat hi') - (Z.to_nat lo') :: get_block_size z0 t0 (f z0)
    | _, _ => [] (*garbage because this shouldn't happen*)
  end
  | Sum n lo hi f => get_block_size z0 t0 (f z0)
  | Guard n b e => get_block_size z0 t0 e
  | Lbind n m e f => get_block_size z0 t0 (f (t0 n))
  | Concat n e1 e2 =>
    match get_block_size z0 t0 e1, get_block_size z0 t0 e2 with
    | x1 :: rest1, x2 :: rest2 => x1 + x2 :: rest1
    | _, _ => []
  end
  | Flatten n e =>
    match get_block_size z0 t0 e with
    | a :: b :: rest => a * b :: rest
    | _ => []
  end
  | Split n z e =>
    match eval_pZexpr'_total z with
    | Some z' =>
      let '(zVal) := (Z.to_nat z') in
      match get_block_size z0 t0 e with
      | x :: rest => ((x + zVal - 1) / zVal) :: zVal :: rest (* ceiling division on zVal *)
      | _ => []
      end
    | _ => []
  end
  | Transpose n e =>
    match get_block_size z0 t0 e with
    | a :: b :: rest => b :: a :: rest
    | _ => []
  end
  | Truncr n z e =>
    match eval_pZexpr'_total z with
      | Some z' =>
        let '(zVal) := (Z.to_nat z') in
        match get_block_size z0 t0 e with
        | x :: rest => (x - zVal) :: rest
        | _ => []
        end
      | _ => []
    end
  | Truncl n z e =>
    match eval_pZexpr'_total z with
      | Some z' =>
        let '(zVal) := (Z.to_nat z') in
        match get_block_size z0 t0 e with
        | x :: rest => (x - zVal) :: rest
        | _ => []
        end
      | _ => []
    end
  | Padr z e =>
    match eval_pZexpr'_total z with
      | Some z' =>
        let '(zVal) := (Z.to_nat z') in
        match get_block_size z0 t0 e with
        | x :: rest => (x + zVal) :: rest
        | _ => []
        end
      | _ => []
    end
  | Padl z e =>
    match eval_pZexpr'_total z with
      | Some z' =>
        let '(zVal) := (Z.to_nat z') in
        match get_block_size z0 t0 e with
        | x :: rest => (x + zVal) :: rest
        | _ => []
        end
      | _ => []
    end
  | Scalar s => []
end.

Definition block_size {var} (dummy : var) {n} (e : pATLexpr' (var_of var) n) : list nat :=
  get_block_size 0 (fun _ => (dummy, 0)) e.

(* idxs are being added in a reversed order, so for interpreting ... *)
(* do we even needs idxs????? perhaps we just need the length??? 
instead of starting with idxs = [], start with idxs = 0, and just increment it *)
Import Blocks.blocks_prog.
Check rule.impl.
Fixpoint lower_pATLexpr' {var n} (e : pATLexpr' (var_of var) n) (idxs : nat) (true_rel : var) : blocks_prog var :=
  match e with
  | Gen n lo hi body =>
    lower_pATLexpr' (body idxs) (S idxs) true_rel
  | Sum n lo hi body => Block 0 {| program.rules := []; program.meta_rules := [] |}
  | Guard n b body =>
    let dimvars := seq idxs n in      (* names m .. m+d-1 *)
    let x := idxs + n in              (* fresh value variable *)
    LetIn (lower_pATLexpr' body idxs true_rel)
      (fun val =>
         Block 0
               {| program.rules :=
                   [rule.impl
                      [{| clause.rel := block_rel.local 0;
                         clause.args := expr.var x ::
                         (* idxs is just a sequence from 0 to n, if turned to # can do a sequence from 0 to # *)
                                          map expr.var (seq 0 idxs) ++
                                          map expr.var dimvars |}]
                      [{| clause.rel := block_rel.input val;
                         clause.args := expr.var x ::
                                          map expr.var (seq 0 idxs) ++
                                          map expr.var dimvars|};
                       {| clause.rel := block_rel.input true_rel; clause.args := [lower_pBexpr' b] |}];
                    rule.impl
                      [{| clause.rel := block_rel.local 0;
                         clause.args := expr.app fn_IZR [expr.app (fn_Lit 0) []] ::
                                          map expr.var (seq 0 idxs) ++
                                          map expr.var dimvars |}]
                      [{| clause.rel := block_rel.input true_rel;
                         clause.args := [expr.app fn_Not [lower_pBexpr' b]] |}]];
                 program.meta_rules := [];
               |})
  | Lbind n m x f =>
    LetIn (lower_pATLexpr' x idxs true_rel) (fun val =>
      lower_pATLexpr' (f (val, (idxs))) idxs true_rel)
  | Concat n e1 e2 =>
      let dimvarO := idxs in
      let dimvars := seq (S idxs) n in
      let x := idxs + S n in
      let out := O in
      let len1 := Z.of_nat match get_block_size 0 (fun _ => (true_rel, 0)) e1 with
                    | [] => 0
                    | n :: _ => n
                    end in
      LetIn (lower_pATLexpr' e1 idxs true_rel)
        (fun val1 =>
           LetIn (lower_pATLexpr' e2 idxs true_rel)
             (fun val2 =>
                Block out
                      {| program.rules :=
                          [rule.impl
                             (* i feel like this might work now : i added in the true_rel statemetns, and also it returns the out, so maybe it works???? *)
                             [{| clause.rel := block_rel.local out; clause.args := expr.var x :: map expr.var (seq 0 idxs) ++ map expr.var (dimvarO :: dimvars) |}]
                             [{| clause.rel := block_rel.input val1; clause.args := expr.var x :: map expr.var (seq 0 idxs) ++ map expr.var (dimvarO :: dimvars) |};
                              {| clause.rel := block_rel.input true_rel; clause.args := [expr.app fn_Lt [expr.var dimvarO; expr.app (fn_Lit len1) []]] |}];
                           rule.impl
                             [{| clause.rel := block_rel.local out; clause.args := expr.var x :: map expr.var (seq 0 idxs) ++ map expr.var (dimvarO :: dimvars) |}]
                             [{| clause.rel := block_rel.input val2; clause.args := expr.var x :: map expr.var (seq 0 idxs) ++
                                                                expr.app fn_Sub [expr.var dimvarO; expr.app (fn_Lit len1) []] ::
                                                                map expr.var dimvars |};
                              {| clause.rel := block_rel.input true_rel; clause.args := [expr.app fn_Le [expr.app (fn_Lit len1) []; expr.var dimvarO]] |}]];
                        program.meta_rules := [];
                      |}))
  | Flatten n e =>
  (* using n instead of e here because you can't get length from e anymore *)
    let dimvarO := idxs in               (* the flattened index *)
    let dimvars := seq (S idxs) n in     (* the remaining n indices *)
    let x := idxs + S n in               (* value variable *)
    let len2 := Z.of_nat match block_size true_rel e with
                  | _ :: b :: _ => b
                  | _ => 0
                  end in
      (* out is probably redundant here but it's just to show that there needs to be some number for the clause.rel of the rule *)
      let out := O in
      LetIn (lower_pATLexpr' e idxs true_rel)
        (fun val =>
           Block out
                 {| program.rules :=
                     [rule.impl
                        [{| clause.rel := block_rel.local out;
                           clause.args :=
                             expr.var x ::
                               map expr.var (seq 0 idxs) ++
                               expr.var dimvarO ::
                               map expr.var dimvars|}]
                        [{| clause.rel := block_rel.input val;
                           clause.args := expr.var x ::
                                            map expr.var (seq 0 idxs) ++
                                            expr.app fn_Divf
                                            [expr.var dimvarO;
                                             expr.app (fn_Lit len2) []] ::
                                            expr.app fn_Mod
                                            [expr.var dimvarO;
                                             expr.app (fn_Lit len2) []] ::
                                            map expr.var dimvars |}]];
                   program.meta_rules := [];
                 |})
    | Split n k e =>
    let dimvar1 := idxs in                (* row *)
    let dimvar2 := S idxs in              (* column *)
    let dimvars := seq (S (S idxs)) n in  (* remaining indices *)
    let x := idxs + S (S n) in            (* value variable *)
    let k' := Z.of_nat (Z.to_nat (
      match eval_pZexpr'_total k with
      | Some kz => kz
      | None => 0 end)) in
    (* this is an issue because there's no way to get the len currently *)
    let len := Z.of_nat match block_size true_rel e with
                    | d :: _ => d
                    | _ => 0
                    end in
    let out := O in
    let pad_start := (len mod k')%Z in
    (* i had to put the facts for the first rule's hypotheses' hypothesis in let statements because there were weird errors with brackets *)
    let eq_check := expr.app fn_Eq [expr.var dimvar1; expr.app (fn_Lit (len / k')) []] in
    let le_check := expr.app fn_Le [expr.app (fn_Lit pad_start) []; expr.var dimvar2] in
    let bound_check := expr.app fn_Not [expr.app fn_And [eq_check; le_check]] in
    LetIn (lower_pATLexpr' e idxs true_rel)
      (fun val =>
         Block out
               {| program.rules :=
                   [rule.impl
                      [{| clause.rel := block_rel.local out;
                         clause.args := expr.var x ::
                                          map expr.var (seq 0 idxs) ++
                                          expr.var dimvar1 ::
                                          expr.var dimvar2 ::
                                          map expr.var dimvars|}]
                      [ {| clause.rel := block_rel.input val;
                          clause.args := expr.var x ::
                                           map expr.var (seq 0 idxs) ++
                                           expr.app fn_Add
                                           [expr.app fn_Mul
                                              [expr.var dimvar1;
                                               expr.app (fn_Lit k') []];
                                            expr.var dimvar2] ::
                                           map expr.var dimvars |};
                        {| clause.rel := block_rel.input true_rel; clause.args := [bound_check] |} ];
                    rule.impl
                      [{| clause.rel := block_rel.local out;
                         clause.args := expr.app fn_IZR [expr.app (fn_Lit 0) []] ::
                                          map expr.var (seq 0 idxs) ++
                                          expr.app (fn_Lit (len / k')) [] ::
                                          expr.var dimvar2 ::
                                          map expr.var dimvars |}]
                      [{| clause.rel := block_rel.input true_rel;
                         clause.args := [expr.app fn_Le
                                           [expr.app (fn_Lit pad_start) [];
                                            expr.var dimvar2]] |}]];
                 program.meta_rules := [] |})
  | Transpose n x =>
    let dimvar1 := idxs in                  (* output row    = input column *)
    let dimvar2 := S idxs in                (* output column = input row    *)
    let dimvars := seq (S (S idxs)) n in
    let v := idxs + S (S n) in              (* value variable *)
      let out := 1 in
        LetIn (lower_pATLexpr' x idxs true_rel)
          (fun val =>
             Block out
                   {| program.rules :=
                       [rule.impl
                          [{| clause.rel := block_rel.local out;
                             clause.args := expr.var v ::
                                              map expr.var (seq 0 idxs) ++
                                              [expr.var dimvar1] ++
                                              [expr.var dimvar2] ++
                                              map expr.var dimvars |}]
                          [{| clause.rel := block_rel.input val;
                             clause.args := expr.var v ::
                                              map expr.var (seq 0 idxs) ++
                                              [expr.var dimvar2] ++
                                              [expr.var dimvar1] ++
                                              map expr.var dimvars |}]];
                     program.meta_rules := [] |})
  | Truncr n k x => lower_pATLexpr' x idxs true_rel
  | Truncl n k e =>
    let dimvar1 := idxs in              (* the one index that gets shifted *)
    let dimvars := seq (S idxs) n in    (* the remaining n indices *)
    let x := idxs + S n in              (* value variable *)
    let k' := Z.of_nat (Z.to_nat (match eval_pZexpr'_total k with
                                  | Some kz => kz | None => 0 end)) in
    let out := O in
    LetIn (lower_pATLexpr' e idxs true_rel)
      (fun val =>
         (* not sure what numbers to use for block's name + values here*)
         Block out
               {| program.rules :=
                   [rule.impl
                      [{| clause.rel := block_rel.local out;
                         clause.args :=
                           expr.var x ::
                             map expr.var (seq 0 idxs) ++
                             expr.var dimvar1 ::
                             map expr.var dimvars |}]
                      [{| clause.rel := block_rel.input val;
                         clause.args :=
                           expr.var x ::
                             map expr.var (seq 0 idxs) ++
                             expr.app fn_Add
                             [expr.app (fn_Lit k') [];
                              expr.var dimvar1] ::
                             map expr.var dimvars  |}]];
                 program.meta_rules := [];
               |})
  | @Padr _ n k e =>
    let dimvar1 := idxs in
    let dimvars := seq (S idxs) n in
    let x := idxs + S n in
    let out := O in
    let len := Z.of_nat match block_size true_rel e with
                        | d :: _ => d | _ => 0 end in
    LetIn (lower_pATLexpr' e idxs true_rel)
      (fun val =>
         Block out
               {| program.rules :=
                   [rule.impl
                      [{| clause.rel := block_rel.local out;
                         clause.args := expr.var x ::
                                          map expr.var (seq 0 idxs) ++
                                          expr.var dimvar1 ::
                                          map expr.var dimvars |}]
                      [{| clause.rel := block_rel.input val;
                         clause.args := expr.var x ::
                                          map expr.var (seq 0 idxs) ++
                                          expr.var dimvar1 ::
                                          map expr.var dimvars|};
                       {| clause.rel := block_rel.input true_rel;
                         clause.args := [expr.app fn_Lt
                                           [expr.var dimvar1;
                                            expr.app (fn_Lit len) []]] |}];
                    rule.impl
                      [{| clause.rel := block_rel.local out;
                         clause.args := expr.app fn_IZR [expr.app (fn_Lit 0) []] ::
                                          map expr.var (seq 0 idxs) ++
                                          expr.var dimvar1 ::
                                          map expr.var dimvars |}]
                      [{| clause.rel := block_rel.input true_rel;
                         clause.args := [expr.app fn_Le
                                           [expr.app (fn_Lit len) [];
                                            expr.var dimvar1]] |}]];
                 program.meta_rules := [];
               |})
  | @Padl _ n k e =>
    let dimvar1 := idxs in
    let dimvars := seq (S idxs) n in
    let x := idxs + S n in
    let k' := Z.of_nat (Z.to_nat (match eval_pZexpr'_total k with
                                  | Some kz => kz | None => 0 end)) in
    let out := O in
    LetIn (lower_pATLexpr' e idxs true_rel)
      (fun val =>
         Block out
               {| program.rules :=
                   [rule.impl
                      [{| clause.rel := block_rel.local out;
                         clause.args := expr.var x ::
                                          map expr.var (seq 0 idxs) ++
                                          expr.var dimvar1 ::
                                          map expr.var dimvars|}]
                      [{| clause.rel := block_rel.input val;
                         clause.args := expr.var x ::
                                          map expr.var (seq 0 idxs) ++
                                          expr.app fn_Sub
                                          [expr.var dimvar1;
                                           expr.app (fn_Lit k') []] ::
                                          map expr.var dimvars |};
                       {| clause.rel := block_rel.input true_rel;
                         clause.args := [expr.app fn_Le
                                           [expr.app (fn_Lit k') [];
                                            expr.var dimvar1]] |}];
                    rule.impl
                      [{| clause.rel := block_rel.local out;
                         clause.args := expr.app fn_IZR [expr.app (fn_Lit 0) []] ::
                                          map expr.var (seq 0 idxs) ++
                                          expr.var dimvar1 ::
                                          map expr.var dimvars |}]
                      [{| clause.rel := block_rel.input true_rel;
                         clause.args := [expr.app fn_Lt
                                           [expr.var dimvar1;
                                            expr.app (fn_Lit k') []]] |}]];
                 program.meta_rules := [];
               |})
  | Scalar x =>
  let '(value, hyps, next_varname) := lower_pSexpr' idxs idxs x in
    Block next_varname
          {| program.rules :=
              [rule.impl
                 [{| clause.rel := block_rel.local next_varname;
                    clause.args := value :: map expr.var (seq 0 idxs) |}]
                 hyps];
            program.meta_rules := [];
          |}
  end.

Definition lower_main {var n} (e : pATLexpr (var_of var) n) (true_rel : var): blocks_prog var :=
  let '(e') := lower_pATLexpr e in
  lower_pATLexpr' e' 0 true_rel.

(* end of compiler, this stuff should go in ATLToDatalog semantics, but that isn't working *)

Fixpoint interp_pZexpr' (e : pZexpr' tagged_Z) : Z :=
  match e with
  | ZBop o x y => interp_Zbop o (interp_pZexpr' x) (interp_pZexpr' y)
  | ZVar x => x
  | ZLit x => x
  | Zopp x => - interp_pZexpr' x
end.

Fixpoint interp_pBexpr' (e : pBexpr' tagged_Z) : bool :=
  match e with
  | BAnd a b => interp_pBexpr' a && interp_pBexpr' b
  | BBop o x y => interp_Bbop o (interp_pZexpr' x) (interp_pZexpr' y)
end.

Fixpoint interp_pSexpr' (e : pATL_Sexpr' interp_type_tagged) : R :=
  match e with
  | Get n x idxs => get_R x (map interp_pZexpr' idxs)
  | SBop o x y => interp_Sbop o (interp_pSexpr' x) (interp_pSexpr' y)
  | SLit z => IZR z
  end.

Fixpoint interp_pATLexpr' {n} (e : pATLexpr' interp_type_tagged n) : interp_type (tensor_n n) :=
  match e with
  | Gen n lo hi body =>
      genr (interp_pZexpr' lo) (interp_pZexpr' hi) (fun x => interp_pATLexpr' (body (itervarZ x)))
  | Sum n0 lo hi body =>
      sumr (interp_pZexpr' lo) (interp_pZexpr' hi) (fun x => interp_pATLexpr' (body (itervarZ x)))
  | Guard n b e1 => iverson (interp_pBexpr' b) (interp_pATLexpr' e1)
  | Lbind n m x f => let_binding (interp_pATLexpr' x) (fun x0 => interp_pATLexpr' (f x0))
  | Concat n x y => (*ATL.concat (interp_pATLexpr' x) (interp_pATLexpr' y) *)
  ATL.concat (interp_pATLexpr' x) (interp_pATLexpr' y)
  | Flatten n x => Common.flatten (interp_pATLexpr' x)
  | Split n k x => Tile (interp_pATLexpr' x) (interp_pZexpr' k)
  | Transpose n x => transpose (interp_pATLexpr' x)
  | Truncr n k x => Common.Truncr (interp_pZexpr' k) (interp_pATLexpr' x)
  | Truncl n k x => Common.Truncl (interp_pZexpr' k) (interp_pATLexpr' x)
  | Padl k x => Common.Padl (interp_pZexpr' k) (interp_pATLexpr' x)
  | Padr k x => Common.Padr (interp_pZexpr' k) (interp_pATLexpr' x)
  | Scalar x => interp_pSexpr' x
  end.

Lemma pZexpr'_works : forall z, interp_pZexpr' (lower_pZexpr z) = interp_pZexpr z.
Proof.
  intros z.
  induction z as
  [ z1 z2 IHz1 z3 IHz2 (* ZBop *)
  | v                   (* ZVar *)
  |                       (* ZZ0 *)
  | p                     (* ZZpos *)
  | p                     (* ZZneg *)
  | n                     (* ZZ_of_nat *)
  | z IHz ].              (* ZZopp *)
  - simpl. rewrite IHz1. rewrite IHz2. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - simpl. rewrite IHz. reflexivity.
Qed.

Lemma pBexpr'_works : forall b, interp_pBexpr' (lower_pBexpr b) = interp_pBexpr b.
Proof.
 intros b.
 induction b as
 [ b1 IHb1 b2 IHb2 (* band *)
 | b p p0 (* bbop *)].
 - simpl. rewrite IHb1. rewrite IHb2. reflexivity.
 - simpl. rewrite !pZexpr'_works. reflexivity.
Qed.

Definition sizeof_var (v : tagged_Z) : option Z := Some (untag_Z v).

Definition dummy_tensor (n : nat) : dim_n n :=
  match n with
  | O => 0%R
  | S n' => []
  end.

Definition dummy (t : type) : interp_type_tagged t :=
  match t with
  | tZ => itervarZ 0
  | tB => true
  | tensor_n n => dummy_tensor n
  end.

(* helper lemma for expr_to_sexpr'_works because the induction was nested so it was messy *)
Lemma eval_pZexpr_const_works (p : pZexpr (interp_type_tagged tZ)) :
  pZexpr_no_vars p ->
  eval_pZexpr_const p = interp_pZexpr p.
Proof.
  induction p; intros Hnv; simpl in Hnv.
  - destruct Hnv as [H1 H2]. simpl. f_equal.
    + apply IHp1. exact H1.
    + apply IHp2. exact H2.
  - contradiction.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - simpl. f_equal. apply IHp. exact Hnv.
Qed.

Lemma expr_to_sexpr'_works (e : pATLexpr interp_type_tagged 0) sz :
  expr_to_sexpr'_ok e ->
  sizeof_prop sizeof_var e sz -> sz = [] ->
  interp_pSexpr' (expr_to_sexpr' e) = interp_pATLexpr e.
Proof.
intros H1 H2 H3.
dependent induction e.
- simpl in H1. contradiction.
- simpl in H1. contradiction.
- simpl in H1. contradiction.
- simpl in H1. contradiction.
- simpl. destruct H2 as [Hlen [Hsz Hv]].
  destruct e eqn:Ee; simpl in Hv; try contradiction.
  simpl. f_equal. rewrite map_map. apply map_ext. intros a.
  apply pZexpr'_works.
- simpl. destruct H2 as [Hsz1 [Hx [Hy [Hok1 Hok2]]]].
  f_equal.
  + eapply IHe1; [reflexivity | reflexivity | | exact Hx | reflexivity].
    simpl in H1. apply H1.
  + eapply IHe2; [reflexivity | reflexivity | | exact Hy | reflexivity].
    simpl in H1. apply H1.
- simpl. f_equal.
  destruct H2 as [Hsz Hnv].
  apply eval_pZexpr_const_works. apply Hnv.
Qed.


Theorem semantics_work : forall {n} (e : pATLexpr interp_type_tagged n) (sz : list nat),
      sizeof_prop sizeof_var e sz ->
      interp_pATLexpr' (lower_pATLexpr e) = interp_pATLexpr e.
Proof.
  intros n e.
  induction e as
  [ n p p0 p1 H                    (* Gen *)
  | n p p0 p1 H                    (* Sum *)
  | n p e IH                       (* Guard *)
  | n m e1 IH1 f IH2               (* Lbind *)
  | n e1 IH1 e2 IH2                (* Concat *)
  | n e IH                         (* Flatten *)
  | n p e IH                       (* Split *)
  | n e IH                         (* Transpose *)
  | n p e IH                       (* Truncr *)
  | n p e IH                       (* Truncl *)
  | n p e IH                       (* Padr *)
  | n p e IH                       (* Padl *)
  | n v                            (* Var *)
  | n e IH l                       (* Get *)
  | s e1 IH1 e2 IH2                (* SBop *)
  | p ].                           (* SIZR *)
  - intros sz szH. simpl. rewrite !pZexpr'_works.
    f_equal. apply functional_extensionality.
    intros x. inversion szH.
    destruct H0 as [hi' [sz' [Hlo [Hhi [Hsz [Hpos Hbody]]]]]].
    rewrite (H (itervarZ x) sz').
    + reflexivity.
    + apply Hbody.
  - intros sz szH. simpl. rewrite !pZexpr'_works.
    f_equal. apply functional_extensionality.
    intros x. rewrite (H (itervarZ x) sz).
    + reflexivity.
    + apply szH.
  - intros sz szH. simpl. rewrite !pBexpr'_works.
    f_equal. apply (IH sz). exact szH.
  - intros sz szH. simpl in szH.
    destruct szH as [sz' [Hsz1 Hsz2]].
    simpl. f_equal.
    + apply (IH1 sz'). apply Hsz1.
    + apply functional_extensionality. intros x.
      rewrite (IH2 x sz).
      * reflexivity.
      * apply Hsz2.
  - intros sz szH. simpl.
    destruct szH as [nx [ny [sz' [Hx [Hy Hsz]]]]].
    f_equal.
    + apply (IH1 (nx :: sz')). apply Hx.
    + apply (IH2 (ny :: sz')). apply Hy.
  - intros sz szH. simpl.
    f_equal.
    destruct szH as [a [b [sz' [He Hsz]]]].
    apply (IH (a :: b :: sz')). apply He.
  - intros sz szH. simpl.
    destruct szH as [a [sz' [k' [He [Hpos Hsz]]]]].
    f_equal.
    + apply (IH (a :: sz')). apply He.
    + apply pZexpr'_works.
  - intros sz szH. simpl.
    destruct szH as [a [b [sz' [He Hsz]]]].
    f_equal. apply (IH (a :: b :: sz')). apply He.
  - intros sz szH. simpl.
    destruct szH as [m [sz' [n' [He [Hn [Hlt Hsz]]]]]].
    f_equal.
    + apply pZexpr'_works.
    + apply (IH (m :: sz')). apply He.
  - intros sz szH. simpl.
    destruct szH as [m [sz' [n' [He [Hn [Hlt Hsz]]]]]].
    f_equal.
    + apply pZexpr'_works.
    + apply (IH (m :: sz')).  apply He.
  - intros sz szH. simpl.
    destruct szH as [m [sz' [n' [He [Hn Hsz]]]]].
    f_equal.
    + apply pZexpr'_works.
    + apply (IH (m :: sz')). apply He.
  - intros sz szH. simpl.
    destruct szH as [m [sz' [n' [He [Hn Hsz]]]]].
    f_equal.
    + apply pZexpr'_works.
    + apply (IH (m :: sz')). apply He.
  (* var case -> different now because it's a get statement, will prove later *)
  - intros sz szH. destruct szH as [Hsz Hn].
    subst n. simpl. reflexivity.
  - intros sz szH.
    destruct szH as [Hlen [Hsz Hv]].
    destruct e eqn:Ee; simpl in Hv; try contradiction.
    simpl. rewrite map_map. f_equal.
    apply map_ext. intros a. apply pZexpr'_works.
  - intros sz szH.
    destruct szH as [Hsz [Hx [Hy [Hok1 Hok2]]]].
    simpl. f_equal.
    + apply (expr_to_sexpr'_works e1 [] Hok1 Hx eq_refl).
    + apply (expr_to_sexpr'_works e2 []).
      * apply Hok2.
      * apply Hy.
      * reflexivity.
  - intros sz szH.
  simpl. f_equal.
  destruct szH as [Hsz Hnv].
  apply eval_pZexpr_const_works. exact Hnv.
Qed.

Inductive wf_pZexpr' {var1 var2} : list (var1 * var2) -> pZexpr' var1 -> pZexpr' var2 -> Prop :=
| wf_ZBop ctx o x1 x2 y1 y2 :
    wf_pZexpr' ctx x1 x2 ->
    wf_pZexpr' ctx y1 y2 ->
    wf_pZexpr' ctx (ZBop o x1 y1) (ZBop o x2 y2)
| wf_ZVar ctx x1 x2 :
    In (x1, x2) ctx ->
    wf_pZexpr' ctx (ZVar x1) (ZVar x2)
| wf_ZLit ctx z :
    wf_pZexpr' ctx (ZLit z) (ZLit z)
| wf_Zopp ctx x1 x2 :
    wf_pZexpr' ctx x1 x2 ->
    wf_pZexpr' ctx (Zopp x1) (Zopp x2).

Definition zctx_elt {var1 var2} (elt : ctx_elt2 var1 var2) : list (var1 tZ * var2 tZ) :=
  match elt with
  | {| ctx_elt_t := tZ; ctx_elt_p1 := p1; ctx_elt_p2 := p2 |} => [(p1, p2)]
  | _ => []
  end.

Definition zctx {var1 var2} (ctx : list (ctx_elt2 var1 var2)) := flat_map zctx_elt ctx.

Inductive wf_pBexpr' {var1 var2} : list (ctx_elt2 var1 var2) -> pBexpr' (var1 tZ) -> pBexpr' (var2 tZ) -> Prop :=
| wf_BAnd ctx a1 a2 b1 b2 :
    wf_pBexpr' ctx a1 a2 ->
    wf_pBexpr' ctx b1 b2 ->
    wf_pBexpr' ctx (BAnd a1 b1) (BAnd a2 b2)
| wf_BBop ctx o x1 x2 y1 y2 :
    wf_pZexpr' (zctx ctx) x1 x2 ->
    wf_pZexpr' (zctx ctx) y1 y2 ->
    wf_pBexpr' ctx (BBop o x1 y1) (BBop o x2 y2).

Inductive wf_pSexpr' {var1 var2} : list (ctx_elt2 var1 var2) -> pATL_Sexpr' var1 -> pATL_Sexpr' var2 -> Prop :=
| wf_Get ctx n v1 v2 idxs1 idxs2 :
  In {| ctx_elt_t := tensor_n n; ctx_elt_p1 := v1; ctx_elt_p2 := v2 |} ctx ->
  Forall2 (wf_pZexpr' (zctx ctx)) idxs1 idxs2 ->
    wf_pSexpr' ctx (Get n v1 idxs1) (Get n v2 idxs2)
| wf_SBop ctx o x1 x2 y1 y2 :
  wf_pSexpr' ctx x1 x2 ->
  wf_pSexpr' ctx y1 y2 ->
  wf_pSexpr' ctx (SBop o x1 y1) (SBop o x2 y2)
| wf_SLit ctx z :
     wf_pSexpr' ctx (SLit z) (SLit z).


Inductive wf_pATL_expr' {var1 var2} : list (ctx_elt2 var1 var2) -> forall n, pATLexpr' var1 n -> pATLexpr' var2 n -> Prop :=
| wf_Gen ctx n lo1 lo2 hi1 hi2 body1 body2 :
  let pZexpr_ctx := (zctx ctx) in
  wf_pZexpr' pZexpr_ctx lo1 lo2 ->
  wf_pZexpr' pZexpr_ctx hi1 hi2 ->
  (forall x1 x2, wf_pATL_expr' ({| ctx_elt_t := tZ; ctx_elt_p1 := x1; ctx_elt_p2 := x2 |} :: ctx) n (body1 x1) (body2 x2)) ->
  wf_pATL_expr' ctx (S n) (Gen n lo1 hi1 body1) (Gen n lo2 hi2 body2)
| wf_Sum ctx n lo1 lo2 hi1 hi2 body1 body2 :
  let pZexpr_ctx := (zctx ctx) in
  wf_pZexpr' pZexpr_ctx lo1 lo2 ->
  wf_pZexpr' pZexpr_ctx hi1 hi2 ->
  (forall x1 x2, wf_pATL_expr' ({| ctx_elt_t := tZ; ctx_elt_p1 := x1; ctx_elt_p2 := x2 |} :: ctx) n (body1 x1) (body2 x2)) ->
  wf_pATL_expr' ctx n (Sum n lo1 hi1 body1) (Sum n lo2 hi2 body2)
| wf_Guard ctx n b1 b2 body1 body2 :
  wf_pBexpr' ctx b1 b2 ->
  wf_pATL_expr' ctx n body1 body2 ->
  wf_pATL_expr' ctx n (Guard n b1 body1) (Guard n b2 body2)
| wf_Lbind ctx n m val1 val2 body1 body2 :
  wf_pATL_expr' ctx n val1 val2 ->
  (forall x1 x2, wf_pATL_expr' ({| ctx_elt_t := tensor_n n; ctx_elt_p1 := x1; ctx_elt_p2 := x2 |} :: ctx) m (body1 x1) (body2 x2)) ->
  wf_pATL_expr' ctx m (Lbind n m val1 body1) (Lbind n m val2 body2)
| wf_Concat ctx n x1 x2 y1 y2 :
  wf_pATL_expr' ctx (S n) x1 x2 ->
  wf_pATL_expr' ctx (S n) y1 y2 ->
  wf_pATL_expr' ctx (S n) (Concat n x1 y1) (Concat n x2 y2)
| wf_Flatten ctx n expr1 expr2 :
  wf_pATL_expr' ctx (S (S n)) expr1 expr2 ->
  wf_pATL_expr' ctx (S n) (Flatten n expr1) (Flatten n expr2)
| wf_Split ctx n k1 k2 e1 e2 :
  wf_pZexpr' (zctx ctx) k1 k2 ->
  wf_pATL_expr' ctx (S n) e1 e2 ->
  wf_pATL_expr' ctx (S (S n)) (Split n k1 e1) (Split n k2 e2)
| wf_Transpose ctx n e1 e2 :
  wf_pATL_expr' ctx (S (S n)) e1 e2 ->
  wf_pATL_expr' ctx (S (S n)) (Transpose n e1) (Transpose n e2)
| wf_Truncr ctx n z1 z2 e1 e2 :
  wf_pZexpr' (zctx ctx) z1 z2 ->
  wf_pATL_expr' ctx (S n) e1 e2 ->
  wf_pATL_expr' ctx (S n) (Truncr n z1 e1) (Truncr n z2 e2)
| wf_Truncl ctx n z1 z2 e1 e2 :
  wf_pZexpr' (zctx ctx) z1 z2 ->
  wf_pATL_expr' ctx (S n) e1 e2 ->
  wf_pATL_expr' ctx (S n) (Truncl n z1 e1) (Truncl n z2 e2)
| wf_Padr ctx n z1 z2 e1 e2 :
  wf_pZexpr' (zctx ctx) z1 z2 ->
  wf_pATL_expr' ctx (S n) e1 e2 ->
  wf_pATL_expr' ctx (S n) (Padr z1 e1) (Padr z2 e2)
| wf_Padl ctx n z1 z2 e1 e2 :
  wf_pZexpr' (zctx ctx) z1 z2 ->
  wf_pATL_expr' ctx (S n) e1 e2 ->
  wf_pATL_expr' ctx (S n) (Padl z1 e1) (Padl z2 e2)
| wf_Scalar ctx s1 s2 :
  wf_pSexpr' ctx s1 s2 ->
  wf_pATL_expr' ctx 0 (Scalar s1) (Scalar s2)
.

Variant value : Type :=
  | Vbool (b : bool)
  | VZ (z : Z)
  | VR (r : R).

Instance value_T : valueT := value.
Definition value_of : R -> value := VR.

Definition interp_fun (f : fn) (args : list value) : option value :=
  match f, args with
  | fn_Add, [VR x; VR y] => Some (VR (x + y))
  | fn_Sub, [VR x; VR y] => Some (VR (x - y))
  | fn_Mul, [VR x; VR y] => Some (VR (x * y))
  | fn_Divf, [VR x; VR y] => Some (VR (x / y))
  | fn_Div, [VR x; VR y] => Some (VR (x / y))
  | fn_Divc, [VZ x; VZ y] => Some (VZ (x // y))
  | fn_Mod, [VZ x; VZ y] => Some (VZ (Z.modulo x y))
  | fn_Opp, [VR x] => Some (VR (- x))
  | fn_Lit z, [] => Some (VZ z)
  | fn_Lt, [VZ x; VZ y] => Some (Vbool (Z.ltb x y))
  | fn_Le, [VZ x; VZ y] => Some (Vbool (Z.leb x y))
  | fn_And, [Vbool x; Vbool y] => Some (Vbool (x && y))
  | fn_Not, [Vbool x] => Some (Vbool (negb x))
  | fn_Eq, [VZ x; VZ y] => Some (Vbool (Z.eqb x y))
  | fn_Add, [VZ x; VZ y] => Some (VZ (x + y)%Z)
  | fn_Sub, [VZ x; VZ y] => Some (VZ (x - y)%Z)
  | fn_Mul, [VZ x; VZ y] => Some (VZ (x * y)%Z)
  | fn_Divf, [VZ x; VZ y] => Some (VZ (x / y)%Z)
  | fn_Opp, [VZ x] => Some (VZ (- x)%Z)
  | fn_IZR, [VZ x] => Some (VR (IZR x))
  | _, _ => None
  end.

Axiom get_nat : value -> nat.
Axiom agg_bop : aggregator -> value -> value -> value.
Axiom agg_id : aggregator -> value.

Instance dsig : datalog_semantics fn aggregator value :=
  { interp_fun := interp_fun; get_nat := get_nat; agg_bop := agg_bop; agg_id := agg_id }.

Context {context : map.map exprvar value} {context_ok : map.ok context}.

Definition untag_zctx {A} (ctx : list (A * tagged_Z)) : list (A * value) :=
  map (fun '(x, y) => (x, VZ (untag_Z y))) ctx.

Definition context_of {var} (ctx : list (ctx_elt2 (var_of var) interp_type_tagged)) : context :=
  map.of_list (untag_zctx (zctx ctx)).

Print expr.interp.
Lemma lower_pZexpr'_works (ctx' : context) (zc : list (nat * tagged_Z))
  (a : pZexpr' nat) (b : pZexpr' tagged_Z) :
  wf_pZexpr' zc a b ->
  Forall (fun '(x, y) => map.get ctx' x = Some (VZ (untag_Z y))) zc ->
  expr.interp ctx' (lower_pZexpr' a) (VZ (interp_pZexpr' b)).
Proof.
intros Hwf Hmap.
induction Hwf.
- simpl. specialize (IHHwf1 Hmap).
specialize (IHHwf2 Hmap).
eapply expr.interp_fun with (args' := [VZ (interp_pZexpr' x2); VZ (interp_pZexpr' y2)]).
  * constructor; [exact IHHwf1 | constructor; [exact IHHwf2 | constructor]].
  * destruct o.
    { cbv [ZBop_to_fn]; simpl. reflexivity. }
    { cbv [ZBop_to_fn]; simpl. reflexivity. }
    { cbv [ZBop_to_fn]; simpl. reflexivity. }
    { cbv [ZBop_to_fn]; simpl. reflexivity. }
    { cbv [ZBop_to_fn]; simpl. reflexivity. }
    { cbv [ZBop_to_fn]; simpl. reflexivity. }
- simpl. eapply expr.interp_var.
  rewrite Forall_forall in Hmap.
  specialize (Hmap (x1, x2) H).
  apply Hmap.
- simpl. eapply expr.interp_fun.
  * constructor.
  * constructor.
- simpl. specialize (IHHwf Hmap).
  eapply expr.interp_fun with (args' := [VZ (interp_pZexpr' x2)]).
  * constructor; [exact IHHwf | constructor].
  * reflexivity.
Qed.

Lemma interp_vars_putmany (m1 m2 : context) (l : list exprvar) (l' : list value) :
  Forall2 (fun x y => map.get m2 x = Some y) l l' ->
  Forall2 (expr.interp (map.putmany m1 m2)) (map expr.var l) l'.
Proof.
  induction 1; simpl.
  - constructor.
  - constructor; [| assumption].
    apply expr.interp_var.
    apply map.get_putmany_right. assumption.
Qed.

Lemma Forall2_firstn' {A B} (R : A -> B -> Prop) n (l : list A) (l' : list B) :
  Forall2 R l l' -> Forall2 R (firstn n l) (firstn n l').
Proof.
  intros H. revert n. induction H; intros [|n]; simpl; constructor; auto.
Qed.

Lemma lower_idxs_works (ctx' : context) (zc : list (nat * tagged_Z))
  (l1 : list (pZexpr' nat)) (l2 : list (pZexpr' tagged_Z)) :
  Forall2 (wf_pZexpr' zc) l1 l2 ->
  Forall (fun '(x, y) => map.get ctx' x = Some (VZ (untag_Z y))) zc ->
  Forall2 (expr.interp ctx') (map lower_pZexpr' l1)
          (map VZ (map interp_pZexpr' l2)).
Proof.
  intros Hwf Hb. induction Hwf; simpl.
  - constructor.
  - constructor.
    + eapply lower_pZexpr'_works; eassumption.
    + exact IHHwf.
Qed.

Lemma context_of_zctx {var} (ctx : list (ctx_elt2 (var_of var) interp_type_tagged)) :
  NoDup (map fst (zctx ctx)) ->
  Forall (fun '(x, y) => map.get (context_of ctx) x = Some (VZ (untag_Z y))) (zctx ctx).
Proof.
  intros Hnd. cbv [context_of]. rewrite Forall_forall.
  intros [x y] Hin.
  apply map.get_of_list_In_NoDup.
  - unfold untag_zctx. rewrite map_map.
    assert (Hk : map (fun x0 : nat * tagged_Z => fst (let '(x1, y0) := x0 in (x1, VZ y0))) (zctx ctx)
               = map fst (zctx ctx)).
  { apply map_ext. intros [a b]. reflexivity. }
  { erewrite map_ext with (g := fst).
    - exact Hnd.
    - intros [a b]. reflexivity. }
  - unfold untag_zctx. apply in_map_iff.
exists (x, y). split; [reflexivity | exact Hin].
Qed.

Lemma Forall2_VZ_map (l : list Z) :
  Forall2 (fun a b => a = VZ b) (map VZ l) l.
Proof. induction l; simpl; constructor; auto. Qed.

Lemma disjoint_of_bounds (s1 s2 : context) lo mid hi :
  (forall k v, map.get s1 k = Some v -> lo <= k < mid) ->
  (forall k v, map.get s2 k = Some v -> mid <= k < hi) ->
  map.disjoint s1 s2.
Proof.
  intros H1 H2 k v1 v2 G1 G2.
  destruct (H1 _ _ G1). destruct (H2 _ _ G2). lia.
Qed.


Fixpoint get_R_opt {n : nat} : dim_n n -> list Z -> option R :=
  match n return dim_n n -> list Z -> option R with
  | O => fun v idxs => 
    (match idxs with 
    | [] => Some v 
    | _ => None end)
  | S n' => fun (v : list (dim_n n')) idxs =>
      match idxs with
      | [] => None
      | i :: idxs' =>
          if (0 <=? i)%Z && (i <? Z.of_nat (Datatypes.length v))%Z
          then get_R_opt (v _[ i ]) idxs'
          else None
      end
  end.

Fixpoint gets_in_range (s : pATL_Sexpr' interp_type_tagged) : Prop :=
  match s with
  | Get _ v idxs => exists r, get_R_opt v (map interp_pZexpr' idxs) = Some r
  | SBop _ x y => gets_in_range x /\ gets_in_range y
  | SLit _ => True
  end.


Lemma get_R_opt_get_R {n} (t : dim_n n) (idxs : list Z) (r : R) :
  get_R_opt t idxs = Some r -> get_R t idxs = r.
Proof.
  revert t idxs. induction n as [| n IH]; intros t idxs H.
  - (* scalar: get_R_opt succeeds only on [] *)
    destruct idxs as [| i rest]; cbn [get_R_opt] in H; [| discriminate].
    assert (E : t = r) by congruence. subst r.
    reflexivity.
  - (* tensor: peel one index, the bounds check must have passed *)
    destruct idxs as [| i rest]; cbn [get_R_opt] in H; [discriminate |].
    match type of H with
    | context [if ?c then _ else _] => destruct c eqn:Hb
    end; [| discriminate].
    simpl. apply IH. exact H.
Qed.

Lemma lower_pSexpr'_correct var ctx (e : pATL_Sexpr' (var_of var)) (e' : pATL_Sexpr' interp_type_tagged) idxs0 idxs0' next_varname datalog_expr hyps next_varname' :
  wf_pSexpr' ctx e e' ->
  gets_in_range e' ->  
  Forall2 (fun x y => map.get (context_of ctx) x = Some y) (seq 0 idxs0) idxs0' -> (* checking that idxs0 matches ctx *)
  lower_pSexpr' idxs0 next_varname e = (datalog_expr, hyps, next_varname') ->
  (forall k, next_varname <= k -> map.get (context_of ctx) k = None) ->
  NoDup (map fst (zctx ctx)) ->
  exists hyps' substn,
    next_varname <= next_varname' /\
    (forall k v, map.get substn k = Some v -> next_varname <= k < next_varname') /\
    Forall2 (clause.interp (map.putmany substn (context_of ctx))) hyps hyps' /\
    Forall (fun hyp' =>
      exists v n depth tensor_val idx_vals,
        In {| ctx_elt_t := tensor_n n; ctx_elt_p1 := (v, depth); ctx_elt_p2 := tensor_val |} ctx /\
        hyp'.(normal_fact.rel) = block_rel.input v /\
        get_R_opt tensor_val idx_vals = Some (get_R tensor_val idx_vals) /\ 
        exists val_arg idx_args,
          val_arg :: firstn depth idxs0' ++ idx_args = hyp'.(normal_fact.args) /\
          Forall2 (fun a b => a = VZ b) idx_args idx_vals /\
          val_arg = value_of (get_R tensor_val idx_vals)) hyps' /\
    expr.interp (map.putmany substn (context_of ctx)) datalog_expr (value_of (interp_pSexpr' e')).
Proof.
  intros Hwf.
  revert idxs0 idxs0' next_varname datalog_expr hyps next_varname'.
  induction Hwf.
  - (* Get *)
    intros idxs0 idxs0' next_varname datalog_expr hyps next_varname' Hlz Hidxs Hcomp Hmap Hnd.
    specialize (Hmap next_varname (le_n _)).
    simpl in *. Tactics.destruct_one_match_hyp. injection Hcomp as <- <- <-.
    exists [ {| normal_fact.rel := block_rel.input v;
                normal_fact.args :=
                  value_of (get_R v2 (map interp_pZexpr' idxs2))
                  :: firstn n0 idxs0' ++ map VZ (map interp_pZexpr' idxs2) |} ].
    exists (map.put map.empty next_varname
              (value_of (get_R v2 (map interp_pZexpr' idxs2)))).
    split; [lia | split; [| split; [| split]]].
    + (* domain bound *)
      intros k v0 H1.
      rewrite map.get_put_dec in H1.
      destruct (Nat.eqb next_varname k) eqn:E.
      * apply Nat.eqb_eq in E. split; lia.
      * rewrite map.get_empty in H1. discriminate.
    + 
    (* clause.interp *)
      constructor; [| constructor].
      cbv [clause.interp]; simpl. split.
      { reflexivity. }
      {
        constructor.
        - eapply expr.interp_var.
          rewrite (map.get_putmany_left _ _ _ Hmap).
          apply map.get_put_same.
        - apply Forall2_app.
          + apply interp_vars_putmany.
          rewrite <- (List.firstn_seq n0 0 idxs0).
          apply Forall2_firstn'. exact Hidxs.
          + eapply lower_idxs_works.
            * exact H0.
            * eapply Forall_impl; [| apply (context_of_zctx ctx Hnd)].
              intros [x y] Hxy. apply map.get_putmany_right. exact Hxy. }
    + (* truth *)
      apply Forall_cons; [| apply Forall_nil].
      exists v, n, n0, v2, (map interp_pZexpr' idxs2).
      split; [exact H |].
      destruct Hlz as [r Hr].
      split; [reflexivity |].
      split; [rewrite Hr; f_equal; symmetry; apply get_R_opt_get_R; exact Hr |].
      exists (value_of (get_R v2 (map interp_pZexpr' idxs2))),
            (map VZ (map interp_pZexpr' idxs2)).
      split; [reflexivity |].
      split; [apply Forall2_VZ_map | reflexivity].
    + (* final expr.interp *)
      eapply expr.interp_var.
      rewrite (map.get_putmany_left _ _ _ Hmap).
      apply map.get_put_same.
  - (* SBop *)
    intros idxs0 idxs0' next_varname datalog_expr hyps next_varname' Hlz Hidxs Hcomp Hmap Hnd.
    simpl in Hcomp.
    destruct (lower_pSexpr' idxs0 next_varname x1) as [[e1 hyps1] nv1] eqn:E1.
    destruct (lower_pSexpr' idxs0 nv1 y1) as [[e2 hyps2] nv2] eqn:E2.
    simpl in Hlz. destruct Hlz as [Hlx Hly].
    invert Hcomp.
    destruct (IHHwf1 _ _ _ _ _ _ Hlx Hidxs E1 Hmap Hnd)
  as (hyps1' & substn1 & Hle1 & Hdom1 & Hint1 & Hforall1 & Hexpr1).
destruct (IHHwf2 _ _ _ _ _ _ Hly Hidxs E2
            (fun k Hk => Hmap k (Nat.le_trans _ _ _ Hle1 Hk)) Hnd)
  as (hyps2' & substn2 & Hle2 & Hdom2 & Hint2 & Hforall2 & Hexpr2).
    exists (hyps1' ++ hyps2'), (map.putmany substn1 substn2).
    pose proof (disjoint_of_bounds substn1 substn2 _ _ _ Hdom1 Hdom2) as Hdisj.
assert (Ext1 : map.extends (map.putmany (map.putmany substn1 substn2) (context_of ctx))
                           (map.putmany substn1 (context_of ctx))).
{ eapply Map.extends_putmany_putmany.
  eapply Map.extends_putmany_left.
  apply Hdisj. }
assert (Ext2 : map.extends (map.putmany (map.putmany substn1 substn2) (context_of ctx))
                           (map.putmany substn2 (context_of ctx))).
{ eapply Map.extends_putmany_putmany.
  eapply Map.extends_putmany_right. }
    split; [| split; [| split; [| split]]].
    + lia.
    + (* domain bound *)
      intros k w Hk.
      destruct (map.get substn2 k) as [w2|] eqn:E.
      * destruct (Hdom2 k w2 E) as [A B]. split; lia.
      * rewrite (map.get_putmany_left _ _ _ E) in Hk.
        destruct (Hdom1 k w Hk) as [A B]. split; lia.
    + (* clause.interp *)
      apply Forall2_app.
      * eapply Forall2_impl; [| exact Hint1].
        intros c f Hcf.
        eapply clause.interp_subst_more; [| exact Hcf].
        eapply Ext1.
      * eapply Forall2_impl; [| exact Hint2].
        intros c f Hcf.
        eapply clause.interp_subst_more; [| exact Hcf].
        apply Ext2.
    + (* truth *)
      apply Forall_app. split; [exact Hforall1 | exact Hforall2].
    + (* final expr.interp *)
      simpl.
      eapply expr.interp_fun
        with (args' := [value_of (interp_pSexpr' x2); value_of (interp_pSexpr' y2)]).
      * constructor.
        -- eapply expr.interp_subst_more; [| exact Hexpr1].
           eapply Ext1.
        -- constructor; [| constructor].
           eapply expr.interp_subst_more; [| exact Hexpr2].
           apply Ext2.
      * destruct o; reflexivity.
  - intros idxs0 idxs0' next_varname datalog_expr hyps next_varname' Hlz Hidxs Hcomp Hmap Hnd.
  simpl in Hcomp.
  injection Hcomp as <- <- <-.
  exists [], map.empty.
  split; [lia | split; [| split; [| split]]].
  + intros k v H1. rewrite map.get_empty in H1. discriminate.
  + constructor.
  + constructor.
  + simpl.
    eapply expr.interp_fun with (args' := [VZ z]).
    * constructor; [| constructor].
    eapply expr.interp_fun with (args' := []).
     { constructor. }
     { reflexivity. }
  * reflexivity.
Qed.


Definition true_rel : result :=
  result.mk (fun args => args = [Vbool true]) (fun _ => False).

Lemma true_rel_normal args : true_rel.(result.normal) args <-> args = [Vbool true].
Proof. reflexivity. Qed.


Lemma get_R_opt_genr {n} (hi : Z) (f : Z -> dim_n n) i rest val :
  get_R_opt (n := S n) (genr 0 hi f) (i :: rest) = Some val ->
  (0 <= i < hi)%Z /\ get_R_opt (f i) rest = Some val.
Proof.
  intros H. cbn [get_R_opt] in H.
  destruct ((0 <=? i)%Z && (i <? Z.of_nat (Datatypes.length (genr 0 hi f)))%Z) eqn:Hb;
    [| discriminate].
  apply Bool.andb_true_iff in Hb. destruct Hb as [Hb0 Hb1].
  apply Z.leb_le in Hb0. apply Z.ltb_lt in Hb1.
  rewrite genr_length in Hb1.
  split; [lia |].
  rewrite get_genr_some in H by lia.
  rewrite Z.add_0_l in H. exact H.
Qed.

Definition complete_at {n} (P : result) (outer : list value)
    (t : interp_type_tagged (tensor_n n)) : Prop :=
  forall idxs val,
    get_R_opt t idxs = Some val ->
    P.(result.normal) (VR val :: outer ++ map VZ idxs).

(* second helper lemma for hidxs2 .... *)
Lemma context_of_ext {var} (ctx : list (ctx_elt2 (var_of var) interp_type_tagged)) a b :
  context_of ({| ctx_elt_t := tZ; ctx_elt_p1 := a; ctx_elt_p2 := b |} :: ctx)
  = map.put (context_of ctx) a (VZ b).
Proof.
  cbv [context_of untag_zctx].
  reflexivity.
Qed.

Lemma ext_not_tensor {var} (a : var_of var tZ) (b : interp_type_tagged tZ)
    (ctx : list (ctx_elt2 (var_of var) interp_type_tagged)) m P depth tv :
  In {| ctx_elt_t := tensor_n m; ctx_elt_p1 := (P, depth); ctx_elt_p2 := tv |}
     ({| ctx_elt_t := tZ; ctx_elt_p1 := a; ctx_elt_p2 := b |} :: ctx) ->
  In {| ctx_elt_t := tensor_n m; ctx_elt_p1 := (P, depth); ctx_elt_p2 := tv |} ctx.
Proof.
  intros [Hin | Hin]; [| exact Hin].
  exfalso.
  pose proof (f_equal (fun c : ctx_elt2 (var_of var) interp_type_tagged
                         => ctx_elt_t _ _ c) Hin) as E.
  simpl in E. discriminate E.
Qed.

Lemma rev_seq_S m : rev (seq 0 (S m)) = m :: rev (seq 0 m).
Proof.
  rewrite seq_S, rev_app_distr. simpl. reflexivity.
Qed.
Lemma ctx_extend_ok ctx (m : nat) idxs0' (i : Z)
    (Hidxs : Forall2 (fun x y => map.get (context_of ctx) x = Some y) (seq 0 m) idxs0')
    (Hfst : map fst (zctx ctx) = rev (seq 0 m))
    (Hdepth : forall k P depth tv,
       In {| ctx_elt_t := tensor_n k; ctx_elt_p1 := (P, depth); ctx_elt_p2 := tv |} ctx ->
       depth <= Datatypes.length idxs0')
    (Hcompl : forall k P depth tv,
       In {| ctx_elt_t := tensor_n k; ctx_elt_p1 := (P, depth); ctx_elt_p2 := tv |} ctx ->
       complete_at P (firstn depth idxs0') tv) :
  let ext := {| ctx_elt_t := tZ; ctx_elt_p1 := m; ctx_elt_p2 := itervarZ i |}
             : ctx_elt2 (var_of result) interp_type_tagged in
  Forall2 (fun x y => map.get (context_of (ext :: ctx)) x = Some y)
          (seq 0 (S m)) (idxs0' ++ [VZ i]) /\
  map fst (zctx (ext :: ctx)) = rev (seq 0 (S m)) /\
  (forall k P depth tv,
     In {| ctx_elt_t := tensor_n k; ctx_elt_p1 := (P, depth); ctx_elt_p2 := tv |}
        (ext :: ctx) ->
     depth <= Datatypes.length (idxs0' ++ [VZ i])) /\
  (forall k P depth tv,
     In {| ctx_elt_t := tensor_n k; ctx_elt_p1 := (P, depth); ctx_elt_p2 := tv |}
        (ext :: ctx) ->
     complete_at P (firstn depth (idxs0' ++ [VZ i])) tv).
Proof.
  intros ext. repeat split.
  - rewrite seq_S. apply Forall2_app.
    + eapply List.Forall2_impl_strong; [exact Hidxs |].
      intros x y Hget Hin _. cbv [ext].
      rewrite (context_of_ext ctx m (itervarZ i)).
      assert (Hne : x <> m).
      { intro Heq. apply in_seq in Hin. lia. }
      rewrite map.get_put_diff by exact Hne. exact Hget.
    + cbv [ext]. constructor; [| constructor].
      rewrite (context_of_ext ctx m (itervarZ i)).
      rewrite map.get_put_same. reflexivity.
  - change (map fst (zctx (ext :: ctx))) with (m :: map fst (zctx ctx)).
    rewrite Hfst, rev_seq_S.
    reflexivity.
  - intros k P depth tv Hin.
    pose proof (Hdepth _ _ _ _ (ext_not_tensor _ _ _ _ _ _ _ Hin)).
    rewrite length_app. simpl. lia.
  - intros k P depth tv Hin.
    pose proof (ext_not_tensor _ _ _ _ _ _ _ Hin) as Hin'.
    pose proof (Hcompl _ _ _ _ Hin') as Hc.
    pose proof (Hdepth _ _ _ _ Hin') as Hd.
    rewrite firstn_app.
    replace (depth - Datatypes.length idxs0')%nat with 0%nat by lia.
    simpl. rewrite app_nil_r. exact Hc.
Qed.


(* shorter way of doing sizeof_prop' *)
Fixpoint lo_zero {n} (e : pATLexpr' interp_type_tagged n) : Prop :=
match e with
| Gen _ lo _ body => interp_pZexpr' lo = 0%Z /\ forall x, lo_zero (body x)
| Sum _ _ _ body => forall x, lo_zero (body x)
| Guard _ _ b => lo_zero b
| Lbind _ _ e1 e2 => lo_zero e1 /\ forall x, lo_zero (e2 x)
| Concat _ x y => lo_zero x /\ lo_zero y /\
    match get_block_size (itervarZ 0%Z) dummy_tensor x with
    | [] => 0
    | k :: _ => k
    end = Datatypes.length (interp_pATLexpr' x) /\
    exists sh,
      consistent (interp_pATLexpr' x) (length (interp_pATLexpr' x), sh) /\
      consistent (interp_pATLexpr' y) (length (interp_pATLexpr' y), sh)
| Flatten _ e1 => lo_zero e1 /\
    let b := match get_block_size (itervarZ 0%Z) dummy_tensor e1 with
             | _ :: b :: _ => b
             | _ => 0
             end in
    0 < b /\
    exists s, consistent (interp_pATLexpr' e1) (length (interp_pATLexpr' e1), (b, s))
| Split n k e1 => lo_zero e1 /\
    eval_pZexpr'_total k = Some (interp_pZexpr' k) /\
    (0 < interp_pZexpr' k)%Z /\
    match get_block_size (itervarZ 0%Z) dummy_tensor e1 with
    | d :: _ => d | [] => 0
    end = Datatypes.length (interp_pATLexpr' e1)
| Transpose _ e1 =>
    lo_zero e1 /\
    exists b s, consistent (interp_pATLexpr' e1)
                  (Datatypes.length (interp_pATLexpr' e1), (b, s))
| Truncr _ _ e1 => lo_zero e1
| Truncl _ k e1 =>
    lo_zero e1 /\
    eval_pZexpr'_total k = Some (interp_pZexpr' k) /\
    (0 <= interp_pZexpr' k)%Z
| Padr _ e1 => lo_zero e1 /\
    match get_block_size (itervarZ 0%Z) dummy_tensor e1 with
    | d :: _ => d | [] => 0
    end = Datatypes.length (interp_pATLexpr' e1)
| Padl k e1 => lo_zero e1 /\
    eval_pZexpr'_total k = Some (interp_pZexpr' k) /\
    (0 <= interp_pZexpr' k)%Z
| Scalar s => gets_in_range s
end.

Lemma lower_pBexpr'_works {var} (ctx : list (ctx_elt2 (var_of var) interp_type_tagged))
    (ctx' : context) (b1 : pBexpr' (var_of var tZ)) (b2 : pBexpr' tagged_Z) :
  wf_pBexpr' ctx b1 b2 ->
  Forall (fun '(x, y) => map.get ctx' x = Some (VZ (untag_Z y))) (zctx ctx) ->
  expr.interp ctx' (lower_pBexpr' b1) (Vbool (interp_pBexpr' b2)).
Proof.
intros Hwf Hmap.
induction Hwf.
- specialize (IHHwf1 Hmap).
  specialize (IHHwf2 Hmap).
  simpl.
  eapply expr.interp_fun
    with (args' := [Vbool (interp_pBexpr' a2); Vbool (interp_pBexpr' b2)]).
  + constructor; [exact IHHwf1 | constructor; [exact IHHwf2 | constructor]].
  + reflexivity.
- destruct o; simpl.
 + eapply expr.interp_fun with (args' := [VZ (interp_pZexpr' x2); VZ (interp_pZexpr' y2)]).
  { constructor.
    * eapply lower_pZexpr'_works; [exact H | exact Hmap].
    * constructor; [eapply lower_pZexpr'_works; [exact H0 | exact Hmap] | constructor]. }
  { reflexivity. }
 + eapply expr.interp_fun with (args' := [VZ (interp_pZexpr' x2); VZ (interp_pZexpr' y2)]).
  { constructor.
    * eapply lower_pZexpr'_works; [exact H | exact Hmap].
    * constructor; [eapply lower_pZexpr'_works; [exact H0 | exact Hmap] | constructor]. }
  { reflexivity. }
 + eapply expr.interp_fun with (args' := [VZ (interp_pZexpr' x2); VZ (interp_pZexpr' y2)]).
  { constructor.
    * eapply lower_pZexpr'_works; [exact H | exact Hmap].
    * constructor; [eapply lower_pZexpr'_works; [exact H0 | exact Hmap] | constructor]. }
  { reflexivity. }
Qed.

(* with the next stuff with idxs, can i removes idxs0 *)
Context {value_eqb : Eqb.Eqb value} {value_eqb_ok : Eqb.Eqb_ok value_eqb}.
Context {value_set : map.map (list value) unit} {value_set_ok : map.ok value_set}.

Lemma interp_LetIn x f :
  blocks_prog.interp (LetIn x f) = blocks_prog.interp (f (blocks_prog.interp x)).
Proof. reflexivity. Qed.

(* lengths: both are short inductions *)
Lemma get_R_opt_length {n} (t : dim_n n) idxs v :
  get_R_opt t idxs = Some v -> Datatypes.length idxs = n.
Proof.
  revert t idxs. induction n as [| n IH]; intros t idxs H.
  - destruct idxs; [reflexivity | simpl in H; discriminate].
  - destruct idxs as [| i idxs']; simpl in H; [discriminate |].
    Tactics.destruct_one_match_hyp; [| discriminate].
    simpl. f_equal. eapply IH. exact H.
Qed.

(* false guard: the zero tensor *)
Lemma get_R_opt_iverson_false {n} (t : dim_n n) idxs v :
  get_R_opt (|[ false ]| t) idxs = Some v -> v = 0%R.
Proof.
revert t idxs. induction n as [| n IH]; intros t idxs H.
 - (* scalar: lookup succeeds only on [] *)
    destruct idxs; cbn [get_R_opt] in H; [| discriminate].
    rewrite iverson_mul_false in H by reflexivity.
    assert (E : scalar_mul 0%R t = v) by congruence.
    rewrite <- E. simpl. ring.
  - (* tensor: peel one index, push the guard inside, use the IH *)
    destruct idxs as [| i rest]; cbn [get_R_opt] in H; [discriminate |].
    Tactics.destruct_one_match_hyp; [| discriminate].
     apply (IH (t _[ i ]) rest).
    etransitivity; [| exact H].
    f_equal. symmetry. apply gp_iverson.
Qed.
Print result.normal.
(* a rule whose hypotheses hold fires inside a block (proof from before) *)
Lemma block_rule_fires (ret : nat) p concl hyps ctx' (nf : normal_fact) (nfs : list normal_fact) :
  In (rule.impl [concl] hyps) (program.rules p) ->
  normal_fact.rel nf = block_rel.local ret ->
  clause.interp ctx' concl nf ->
  Forall2 (clause.interp ctx') hyps nfs ->
  Forall (fun f => inp_holds (fact.normal f)) nfs ->
  result.normal (blocks_prog.interp (Block ret p)) (normal_fact.args nf).
Proof.
intros Hin Hrel Hc Hh Hinp.
  cbn [blocks_prog.interp]. unfold result.of_facts. simpl.
  destruct nf as [rel args]. simpl in *. subst rel.
  eapply Pftree.pftree.step with (l := map fact.normal nfs).
  - (* one derivation step using this rule *)
    apply program.rule_step.
    apply Exists_exists.
    exists (rule.impl [concl] hyps). split; [exact Hin |].
    apply rule.interp_impl with (ctx := ctx').
    + constructor. exact Hc.
    + exact Hh.
  - (* every hypothesis fact is an input fact, so a leaf *)
    apply Forall_map.
    eapply Forall_impl; [| exact Hinp].
    intros f Hf. apply Pftree.pftree.leaf. exact Hf.
Qed.

Lemma interp_vars (s : context) (l : list exprvar) (l' : list value) :
  Forall2 (fun x y => map.get s x = Some y) l l' ->
  Forall2 (expr.interp s) (map expr.var l) l'.
Proof. 
induction 1; simpl; constructor.
- apply expr.interp_var. apply H.
- assumption.
Qed.

Lemma of_list_combine_seq m (idxs : list Z) :
  Forall2 (fun k y => map.get (map.of_list (combine (seq m (Datatypes.length idxs)) (map VZ idxs))) k = Some y)
          (seq m (Datatypes.length idxs)) (map VZ idxs).
Proof.
  revert m. induction idxs as [| i idxs IH]; intros m; simpl.
  - constructor.
  - constructor.
    * apply map.get_put_same.
    * eapply List.Forall2_impl_strong; [exact (IH (S m)) |].
      intros k y0 Hk Hin _. apply in_seq in Hin.
      rewrite map.get_put_diff by lia. exact Hk.
Qed.


(* the substitution for both rules, stated with an exists so you never
   have to match a let-expression *)
Lemma block_subst_ok (ctx : list (ctx_elt2 (var_of result) interp_type_tagged))
    m idxs0' (idxs : list Z) n (v : value) :
  Forall2 (fun x y => map.get (context_of ctx) x = Some y) (seq 0 m) idxs0' ->
  map fst (zctx ctx) = rev (seq 0 m) ->
  Datatypes.length idxs = n ->
  exists s : context,
    Forall2 (expr.interp s) (map expr.var (seq 0 m)) idxs0' /\
    Forall2 (expr.interp s) (map expr.var (seq m n)) (map VZ idxs) /\
    map.get s (m + n) = Some v /\
    map.extends s (context_of ctx).
Proof.
intros H H0 H1. subst n.
exists (map.putmany (map.put (map.of_list (combine (seq m
  (Datatypes.length idxs)) (map VZ idxs))) (m + Datatypes.length idxs) v) (context_of ctx)).
assert (Hnone : forall k : nat, m <= k -> map.get (@context_of result ctx) k = None).
- intros k Hk. unfold context_of.
    eapply Map.get_of_list_not_In; try exact context_ok.
    intro Hin. apply in_map_iff in Hin as ([k' v'] & Hk' & Hin). simpl in Hk'. subst k'.
    unfold untag_zctx in Hin.
    apply in_map_iff in Hin as ([a b] & E & Hin).
    assert (a = k) by (inversion E; reflexivity). subst a.
    assert (Hk2 : In k (map fst (zctx ctx))) by exact (in_map fst _ (k, b) Hin).
    rewrite H0, <- in_rev, in_seq in Hk2. lia.
- split; [| split; [| split]].
  * apply interp_vars_putmany. apply H.
  * apply interp_vars.
    eapply List.Forall2_impl_strong; [apply of_list_combine_seq |].
    intros k y Hk Hin _. apply in_seq in Hin. 
    rewrite map.get_putmany_left by (apply Hnone; lia).
    rewrite map.get_put_diff by lia.
    exact Hk.
  * assert (Hmiss : map.get (context_of ctx) (m + Datatypes.length idxs) = None) 
    by (apply Hnone; lia). rewrite (map.get_putmany_left _ _ _ Hmiss). 
    apply map.get_put_same.
  * apply Map.extends_putmany_right.
Qed.

Definition ctx_depth (c : ctx_elt2 (var_of result) interp_type_tagged) : nat :=
  match c with
  | {| ctx_elt_t := t; ctx_elt_p1 := p |} =>
      match t return var_of result t -> nat with
      | tensor_n _ => fun p => snd p
      | _ => fun _ => 0
      end p
  end.

Definition entry_complete (idxs0' : list value)
  (c : ctx_elt2 (var_of result) interp_type_tagged) : Prop :=
match c with
| {| ctx_elt_t := t; ctx_elt_p1 := p; ctx_elt_p2 := tv |} =>
    match t return var_of result t -> interp_type_tagged t -> Prop with
    | tensor_n k => fun p tv => complete_at (fst p) (firstn (snd p) idxs0') tv
    | _ => fun _ _ => True
    end p tv
end.

(* get returns the element nth_error finds; the default never matters *)
Lemma get_nth_error {X} {H : TensorElem X} (l : list X) (i : Z) (w : X) :
  (0 <= i)%Z -> nth_error l (Z.to_nat i) = Some w -> l _[ i ] = w.
Proof.
  intros Hi E.
  destruct l as [| x l]; [destruct (Z.to_nat i); discriminate |].
  unfold get.
  destruct i as [| p | p]; [| | lia]; rewrite E; reflexivity.
Qed.

Lemma get_app_l {X} {H : TensorElem X} (l1 l2 : list X) (i : Z) :
  (0 <= i < Z.of_nat (Datatypes.length l1))%Z ->
  (l1 ++ l2) _[ i ] = l1 _[ i ].
Proof.
  intros Hi.
  destruct (nth_error l1 (Z.to_nat i)) as [w |] eqn:E;
    [| apply nth_error_None in E; lia].
  rewrite (get_nth_error l1 i w) by (lia || exact E).
  apply get_nth_error; [lia |].
  rewrite nth_error_app1 by lia. exact E.
Qed.

Lemma get_app_r {X} {H : TensorElem X} (l1 l2 : list X) (i : Z) :
  (Z.of_nat (Datatypes.length l1) <= i)%Z ->
  (i - Z.of_nat (Datatypes.length l1) < Z.of_nat (Datatypes.length l2))%Z ->
  (l1 ++ l2) _[ i ] = l2 _[ i - Z.of_nat (Datatypes.length l1) ].
Proof.
  intros Hge Hlt.
  destruct (nth_error l2 (Z.to_nat (i - Z.of_nat (Datatypes.length l1)))) as [w |] eqn:E;
    [| apply nth_error_None in E; lia].
  rewrite (get_nth_error l2 _ w) by (lia || exact E).
  apply get_nth_error; [lia |].
  rewrite nth_error_app2 by lia.
  replace (Z.to_nat i - Datatypes.length l1)
    with (Z.to_nat (i - Z.of_nat (Datatypes.length l1))) by lia.
  exact E.
Qed.

Lemma get_R_opt_concat {n} (x y : dim_n (S n)) (sh : shape)
    (i : Z) (rest : list Z) (v : R) :
  consistent x (Datatypes.length x, sh) ->
  consistent y (Datatypes.length y, sh) ->
  get_R_opt (n := S n) (x <++> y) (i :: rest) = Some v ->
  ((i < Z.of_nat (Datatypes.length x))%Z /\ get_R_opt x (i :: rest) = Some v) \/
  ((Z.of_nat (Datatypes.length x) <= i)%Z /\
   get_R_opt y ((i - Z.of_nat (Datatypes.length x))%Z :: rest) = Some v).
Proof.
  intros Hx Hy H.
  assert (E : get_R_opt (n := S n) (x <++> y) (i :: rest)
            = get_R_opt (n := S n) (x ++ y) (i :: rest)).
  { f_equal. eapply concat_is_app; eassumption. }
  rewrite E in H.
  cbn [get_R_opt] in H.
  match type of H with
  | context [if ?c then _ else _] => destruct c eqn:Hb
  end; [| discriminate].
  apply Bool.andb_true_iff in Hb. destruct Hb as [Hb0 Hb1].
  apply Z.leb_le in Hb0. apply Z.ltb_lt in Hb1.
  rewrite length_app in Hb1.
  destruct (Z.lt_ge_cases i (Z.of_nat (Datatypes.length x))) as [Hlt | Hge].
  - (* entry comes from x *)
    left. split; [exact Hlt |].
    rewrite get_app_l in H by (split; [exact Hb0 | exact Hlt]).
    simpl. rewrite H.
    match goal with
    | |- context [if ?c then _ else _] => destruct c eqn:C
    end; [reflexivity |].
    apply Bool.andb_false_iff in C. 
    exfalso.
    destruct C as [C | C]; [apply Z.leb_gt in C; lia |].
    apply Z.ltb_ge in C.
    exact (Z.lt_irrefl i (Z.lt_le_trans _ _ _ Hlt C)).
  - (* entry comes from y, shifted by length x *)
    right. split; [exact Hge |].
    assert (Hj0 : (0 <= i - Z.of_nat (Datatypes.length x))%Z).
    { apply Z.le_0_sub. exact Hge. }
    assert (Hj1 : (i - Z.of_nat (Datatypes.length x) < Z.of_nat (Datatypes.length y))%Z).
    { apply Z.lt_sub_lt_add_l. rewrite <- Znat.Nat2Z.inj_add. exact Hb1. }
    rewrite get_app_r in H by assumption.
    simpl.
    match goal with
    | |- context [if ?c then _ else _] => destruct c eqn:C
    end.
    + exact H.
    + exfalso.
      apply Bool.andb_false_iff in C.
      destruct C as [C | C].
      * apply Z.leb_gt in C. exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ C Hj0)).
      * apply Z.ltb_ge in C. exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ Hj1 C)).
Qed.

Lemma eval_total_wf (ctx : list (ctx_elt2 (var_of result) interp_type_tagged))
    (k1 : pZexpr' (var_of result tZ)) (k2 : pZexpr' (interp_type_tagged tZ)) :
  wf_pZexpr' (zctx ctx) k1 k2 -> eval_pZexpr'_total k1 = eval_pZexpr'_total k2.
Proof.
intros H.
  induction H; cbn [eval_pZexpr'_total].
  all: try reflexivity.
  all: try (rewrite IHwf_pZexpr'1, IHwf_pZexpr'2; reflexivity).
  all: try (rewrite IHwf_pZexpr'; reflexivity).
Qed.

Lemma get_block_size_wf ctx n (e : pATLexpr' (var_of result) n)
    (e' : pATLexpr' interp_type_tagged n) :
  wf_pATL_expr' ctx n e e' ->
  get_block_size 0 (fun _ => (true_rel, 0)) e = get_block_size (itervarZ 0%Z) dummy_tensor e'.
Proof.
intros Hwf.
    induction Hwf; cbn [get_block_size].
  - (* Gen *)
    pose proof (eval_total_wf _ _ _ H) as Elo.
    pose proof (eval_total_wf _ _ _ H0) as Ehi.
    simpl in Elo, Ehi.
    rewrite (H2 0 (itervarZ 0%Z)).
    match goal with |- context [@eval_pZexpr'_total ?v1 hi1] =>
    match goal with |- context [@eval_pZexpr'_total ?v2 hi2] =>
      assert (Eh : @eval_pZexpr'_total v1 hi1 = @eval_pZexpr'_total v2 hi2) by exact Ehi end end.
    match goal with |- context [@eval_pZexpr'_total ?v1 lo1] =>
    match goal with |- context [@eval_pZexpr'_total ?v2 lo2] =>
      assert (El : @eval_pZexpr'_total v1 lo1 = @eval_pZexpr'_total v2 lo2) by exact Elo end end.
    rewrite Eh, El. reflexivity.
  - (* Sum *)
    exact (H2 0 (itervarZ 0%Z)).
  - (* Guard *)
    exact IHHwf.
  - (* Lbind *)
    exact (H0 (true_rel, 0) (dummy_tensor n)).
  - (* Concat *)
    rewrite IHHwf1, IHHwf2. reflexivity.
  - (* Flatten *)
    rewrite IHHwf. reflexivity.
  - (* Split *)
    rewrite (eval_total_wf _ _ _ H), IHHwf. reflexivity.
  - (* Transpose *)
    rewrite IHHwf. reflexivity.
  - (* Truncr *)
    rewrite (eval_total_wf _ _ _ H), IHHwf. reflexivity.
  - (* Truncl *)
    rewrite (eval_total_wf _ _ _ H), IHHwf. reflexivity.
  - (* Padr *)
    rewrite (eval_total_wf _ _ _ H), IHHwf. reflexivity.
  - (* Padl *)
    rewrite (eval_total_wf _ _ _ H), IHHwf. reflexivity.
  - (* Scalar *)
    reflexivity.
Qed.

Lemma get_R_opt_flatten {n} (t : dim_n (S (S n))) (b : nat) s k rest v :
  0 < b ->
  consistent t (length t, (b, s)) ->
  get_R_opt (n := S n) (Common.flatten t) (k :: rest) = Some v ->
  get_R_opt t ((k / Z.of_nat b)%Z :: (k mod Z.of_nat b)%Z :: rest) = Some v.
Proof.
  intros Hb Hc Hget.
  assert (Hbz : (0 < Z.of_nat b)%Z) by lia.
  (* length of the flattened tensor is b * length t *)
  pose proof (consistent_length _ _ _ (consistent_flatten _ _ _ _ Hc)) as Hcf.
  (* every row, in particular row 0 and row q, has length b *)
  assert (Hrow : forall j, length (t _[j]) = b).
  { intros j. eapply consistent_length. eapply consistent_get. exact Hc. }
  (* unpack Hget: bounds on k, then the lookup in row k of flatten t *)
  cbn [get_R_opt] in Hget.
  match type of Hget with context [if ?c then _ else _] => destruct c eqn:Hkb end;
    [| discriminate].
  apply Bool.andb_true_iff in Hkb as [Hk0 Hk1].
  apply Z.leb_le in Hk0. apply Z.ltb_lt in Hk1.
  assert (Hk1' : (k < Z.of_nat b * Z.of_nat (length t))%Z).
  { rewrite <- Znat.Nat2Z.inj_mul, <- Hcf. exact Hk1. }
  (* k = b*q + r, with 0 <= r < b and 0 <= q < length t *)
  pose proof (Z.div_mod k (Z.of_nat b) ltac:(lia)) as Hk.
  pose proof (Z.mod_pos_bound k (Z.of_nat b) Hbz) as Hr.
  pose proof (Z.div_pos k (Z.of_nat b) Hk0 Hbz) as Hq0.
  set (q := (k / Z.of_nat b)%Z) in *.
  set (r := (k mod Z.of_nat b)%Z) in *.
  assert (Hq1 : (q < Z.of_nat (length t))%Z) by nia.
  (* the key fact: entry k of flatten t is entry (q, r) of t *)
  assert (Hfl : Common.flatten t _[k] = t _[q; r]).
  { replace (Common.flatten t)
      with (Common.flatten_trunc (length t * length (t _[0])) t)
      by (unfold Common.flatten, Common.flatten_trunc;
          rewrite Znat.Nat2Z.inj_mul; reflexivity).
    rewrite Hk. replace (Z.of_nat b * q + r)%Z with (q * Z.of_nat b + r)%Z by lia.
    rewrite (Reshape.get_flatten_trunc (length t) _ q r b t s Hc); try lia.
    2:{ (* side goal: 0 < length t * length (t _[0]) *)
        apply Nat.mul_pos_pos; [lia | rewrite Hrow; exact Hb]. }
    (* main goal: the iverson guard is true *)
    match goal with |- context [(|[ ?c ]| _)] => destruct c eqn:G end.
    - apply true_iverson.
    - exfalso. apply Z.ltb_ge in G.
      pose proof (Hrow 0%Z) as H0. rewrite Znat.Nat2Z.inj_mul in G. nia. } 
  match type of Hget with context [get_R_opt ?a _] =>
    assert (Ea : a = t _[q; r]) by exact Hfl end.
  rewrite Ea in Hget.
  (* now walk the goal: bounds on q, bounds on r, then the same lookup *)
  cbn [get_R_opt].
  match goal with |- context [if ?c then _ else _] => destruct c eqn:Cq end.
  2:{ exfalso. apply Bool.andb_false_iff in Cq as [C | C];
      [apply Z.leb_gt in C | apply Z.ltb_ge in C].
      * lia.
      * exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ Hq1 C)). }
  match goal with |- context [if ?c then _ else _] => destruct c eqn:Cr end.
  2:{ exfalso. rewrite Hrow in Cr. apply Bool.andb_false_iff in Cr as [C | C];
      [apply Z.leb_gt in C | apply Z.ltb_ge in C]; lia. }
  exact Hget.
Qed.

Lemma get_R_opt_split {n} (kz : Z) (t : dim_n (S n)) (i j : Z) (rest : list Z) (v : R) :
  (0 < kz)%Z ->
  get_R_opt (n := S (S n)) (Tile t kz) (i :: j :: rest) = Some v ->
  let len := Z.of_nat (Datatypes.length t) in
  ((i * kz + j < len)%Z /\ get_R_opt t ((i * kz + j)%Z :: rest) = Some v) \/
  ((len <= i * kz + j)%Z /\ v = 0%R /\ i = (len / kz)%Z /\ (len mod kz <= j)%Z).
Proof.
  intros Hk Hget. cbv zeta.
  unfold Tile, tile in Hget.
  cbn [get_R_opt] in Hget.
  (* bound on i *)
  match type of Hget with context [if ?c then _ else _] => destruct c eqn:Ci end;
    [| discriminate].
  apply Bool.andb_true_iff in Ci as [Ci0 Ci1].
  apply Z.leb_le in Ci0. apply Z.ltb_lt in Ci1.
  rewrite gen_length in Ci1.
  unfold div_ceil in Ci1.
  rewrite get_gen_some in Hget; [| | lia].
  2:{ unfold div_ceil. lia. }
  cbv beta in Hget.
  (* bound on j *)
  match type of Hget with context [if ?c then _ else _] => destruct c eqn:Cj end;
    [| discriminate].
  apply Bool.andb_true_iff in Cj as [Cj0 Cj1].
  apply Z.leb_le in Cj0. apply Z.ltb_lt in Cj1.
  rewrite gen_length in Cj1.
  rewrite get_gen_some in Hget; [| lia | lia].
  (* now Hget : get_R_opt (|[ i*kz+j <? len ]| t _[i*kz+j]) rest = Some v *)
  match type of Hget with context [(|[ ?c ]| _)] => destruct c eqn:G end.
  - (* in range: an entry of t *)
    left. apply Z.ltb_lt in G.      
    rewrite (Znat.Z2Nat.id kz) in G, Hget by lia.
    split; [exact G |].
    rewrite true_iverson in Hget.
    cbn [get_R_opt].
    match goal with |- context [if ?c then _ else _] => destruct c eqn:C end.
    + exact Hget.
    + exfalso. apply Bool.andb_false_iff in C as [C | C].
      * apply Z.leb_gt in C. nia.
      * apply Z.ltb_ge in C. exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ G C)).
  - (* past the end: the zero padding *)
    right. apply Z.ltb_ge in G.
    pose proof (Z.mul_div_le (Z.of_nat (Datatypes.length t) + kz - 1) kz Hk) as Hdiv.
    assert (Hlt : (i * kz < Z.of_nat (Datatypes.length t))%Z).
      { rewrite !(Znat.Z2Nat.id kz) in Ci1, Cj1, G, Hget by lia.
    rewrite Znat.Z2Nat.id in Ci1 by (apply Z.div_pos; lia).
    set (D := ((Z.of_nat (Datatypes.length t) + kz - 1) / kz)%Z) in *.
    assert (Hi1 : (kz * (i + 1) <= kz * D)%Z)
      by (apply Z.mul_le_mono_nonneg_l; lia).
    lia. }
    assert (Hi : i = (Z.of_nat (Datatypes.length t) / kz)%Z).
    { apply Z.div_unique with (Z.of_nat (Datatypes.length t) - kz * i)%Z;
        [left; nia | ring]. }
    repeat split.
    + rewrite (Znat.Z2Nat.id kz) in G by lia. exact G.
    + eapply get_R_opt_iverson_false. exact Hget.
    + exact Hi.
    + rewrite Z.mod_eq by lia. rewrite <- Hi. nia.
Qed.

Lemma get_R_opt_transpose {n} (t : dim_n (S (S n))) (b : nat) s i j rest v :
  consistent t (length t, (b, s)) -> 
  get_R_opt (n := S (S n)) (transpose t) (i :: j :: rest) = Some v ->
  get_R_opt t (j :: i :: rest) = Some v.
Proof.
  intros Hc Hget.
  pose proof (consistent_transpose _ _ _ _ Hc) as Hct.
  pose proof (consistent_length _ _ _ Hct) as Htlen.
  assert (Hrowlen : length (transpose t _[i]) = length t) by (eapply get_length; exact Hct).
  assert (Hcollen : length (t _[j]) = b)                  by (eapply get_length; exact Hc).

  cbn [get_R_opt] in Hget.

  (* first guard: 0 <= i < length (transpose t) = b *)
  match type of Hget with context [if ?c then _ else _] => destruct c eqn:Ci end;
    [| discriminate].
  apply Bool.andb_true_iff in Ci as [Hi0 Hi1].
  apply Z.leb_le in Hi0. apply Z.ltb_lt in Hi1.
  assert (Hib : (i < Z.of_nat b)%Z) by (rewrite <- Htlen; exact Hi1).

  (* second guard: 0 <= j < length (transpose t _[i]) = length t *)
  match type of Hget with context [if ?c then _ else _] => destruct c eqn:Cj end;
    [| discriminate].
  apply Bool.andb_true_iff in Cj as [Hj0 Hj1].
  apply Z.leb_le in Hj0. apply Z.ltb_lt in Hj1.
  assert (Hjn : (j < Z.of_nat (Datatypes.length t))%Z) by (rewrite <- Hrowlen; exact Hj1).
  assert (Hget' : get_R_opt (t _[j; i]) rest = Some v).
  - match type of Hget with context [get_R_opt ?a _] =>
    assert (Ea : a = t _[j; i])
      by exact (transpose_get_get t i j _ b s Hc Hi0 Hib Hj0 Hjn) end.
    rewrite Ea in Hget.
    exact Hget.
  -   cbn [get_R_opt].
  match goal with |- context [if ?c then _ else _] => destruct c eqn:Cj' end.
  2:{ exfalso. apply Bool.andb_false_iff in Cj' as [C | C].
      - apply Z.leb_gt in C; lia.
      - apply Z.ltb_ge in C.
        assert (HL : (Z.of_nat (Datatypes.length t) <= j)%Z) by exact C.
        lia. }
  match goal with |- context [if ?c then _ else _] => destruct c eqn:Ci' end.
  2:{ exfalso. apply Bool.andb_false_iff in Ci' as [C | C].
      - apply Z.leb_gt in C; lia.
      - apply Z.ltb_ge in C.
        assert (HL : (Z.of_nat b <= i)%Z) by (rewrite <- Hcollen; exact C).
        lia. }
  exact Hget'.
Qed.

Lemma get_R_opt_truncr {n} (k : Z) (t : dim_n (S n)) (idxs : list Z) (v : R) :
  get_R_opt (n := S n) (Common.Truncr k t) idxs = Some v ->
  get_R_opt t idxs = Some v.
Proof.
  intros Hget.
  destruct idxs as [| i rest]; [cbn in Hget; discriminate |].
  unfold Common.Truncr, truncr in Hget.
  apply get_R_opt_genr in Hget as [Hi Hrest].
  cbn [get_R_opt].
  match goal with |- context [if ?c then _ else _] => destruct c eqn:Ci end.
  2:{ exfalso.
      assert (Hsub : (Datatypes.length t - Z.to_nat k <= Datatypes.length t)%nat) by lia.
      apply Bool.andb_false_iff in Ci as [C | C].
      - apply Z.leb_gt in C; lia.
      - apply Z.ltb_ge in C.
        destruct Hi as [Hi0 Hi1].
  assert (Hcontra : (Z.of_nat (Datatypes.length t)
                     < Z.of_nat (Datatypes.length t - Z.to_nat k))%Z)
    by (eapply Z.le_lt_trans; [ exact C | exact Hi1 ]).
  lia. }
  exact Hrest.
Qed.

Lemma get_R_opt_truncl {n} (kz : Z) (t : dim_n (S n)) (i : Z) (rest : list Z) (v : R) :
  (0 <= kz)%Z ->
  get_R_opt (n := S n) (Common.Truncl kz t) (i :: rest) = Some v ->
  get_R_opt t ((kz + i)%Z :: rest) = Some v.
Proof.
intros Hk Hget.
  unfold Common.Truncl, truncl in Hget.
  apply get_R_opt_genr in Hget as [[Hi0 Hi1] Hrest].
  rewrite Znat.Z2Nat.id in Hrest by exact Hk.    
  rewrite (Z.add_comm i kz) in Hrest.      
  cbn [get_R_opt].
  match goal with |- context [if ?c then _ else _] => destruct c eqn:Ci end.
  2:{ exfalso. apply Bool.andb_false_iff in Ci as [C | C].
      - apply Z.leb_gt in C; lia.
      - apply Z.ltb_ge in C.
        assert (Hcon : (Z.of_nat (Datatypes.length t) <= kz + i)%Z) by exact C.
        lia. }
  exact Hrest.
Qed.

Lemma get_R_opt_padr {n} (k : Z) (t : dim_n (S n)) (i : Z) (rest : list Z) (v : R) :
  get_R_opt (n := S n) (Common.Padr k t) (i :: rest) = Some v ->
  let len := Z.of_nat (Datatypes.length t) in
  ((i < len)%Z /\ get_R_opt t (i :: rest) = Some v) \/
  ((len <= i)%Z /\ v = 0%R).
Proof.
  intros Hget. cbn zeta.
  unfold Common.Padr, pad_r in Hget.
  apply get_R_opt_genr in Hget as [[Hi0 Hi1] Hrest].
  destruct (Z.lt_ge_cases i (Z.of_nat (Datatypes.length t))) as [Hlt | Hge].
  - (* in range *)
    left. split; [ exact Hlt | ].
    assert (Hb : (i <? Z.of_nat (Datatypes.length t))%Z = true)
      by (apply Z.ltb_lt; exact Hlt).
    assert (Hr : get_R_opt (|[ true ]| (t _[i])) rest = Some v)
      by (rewrite <- Hb; exact Hrest).
    rewrite true_iverson in Hr.
    (* Hr : get_R_opt (t _[i]) rest = Some v, now in your form *)
    cbn [get_R_opt].
    match goal with |- context [if ?c then _ else _] => destruct c eqn:Ci end.
    2:{ exfalso. apply Bool.andb_false_iff in Ci as [C | C];
        [apply Z.leb_gt in C | apply Z.ltb_ge in C].
        * lia.
        * assert (C' : (Z.of_nat (Datatypes.length t) <= i)%Z) by exact C.
        lia. }
    exact Hr.
  - (* out of range *)
    right. split; [ lia | ].
    assert (Hb : (i <? Z.of_nat (Datatypes.length t))%Z = false)
      by (apply Z.ltb_ge; lia).
    assert (Hr : get_R_opt (|[ false ]| (t _[i])) rest = Some v)
      by (rewrite <- Hb; exact Hrest).
    eapply get_R_opt_iverson_false. exact Hr.
Qed.

Lemma get_R_opt_padl {n} (k : Z) (t : dim_n (S n)) (i : Z) (rest : list Z) (v : R) :
  (0 <= k)%Z ->
  get_R_opt (n := S n) (Common.Padl k t) (i :: rest) = Some v ->
  ((k <= i)%Z /\ get_R_opt t ((i - k)%Z :: rest) = Some v) \/
  ((i < k)%Z /\ v = 0%R).
Proof.
  intros Hk Hget. cbn zeta.
  unfold Common.Padl, pad_l in Hget.
  apply get_R_opt_genr in Hget as [[Hi0 Hi1] Hrest].
  rewrite Znat.Z2Nat.id in Hrest by exact Hk.     (* collapse Z.of_nat (Z.to_nat k) -> k *)
  (* Hrest : get_R_opt (|[ k <=? i ]| t _[ i - k ]) rest = Some v *)

  destruct (Z.le_gt_cases k i) as [Hge | Hlt].

  - (* k <= i *)
    left. split; [ exact Hge | ].
    assert (Hb : (k <=? i)%Z = true) by (apply Z.leb_le; exact Hge).
    assert (Hr : get_R_opt (|[ true ]| (t _[ i - k ])) rest = Some v)
      by (rewrite <- Hb; exact Hrest).
    rewrite true_iverson in Hr.
    cbn [get_R_opt].
    match goal with |- context [if ?c then _ else _] => destruct c eqn:Ci end.
    2:{ exfalso. apply Bool.andb_false_iff in Ci as [C | C].
        - apply Z.leb_gt in C; lia.
        - apply Z.ltb_ge in C.
          assert (C' : (Z.of_nat (Datatypes.length t) <= i - k)%Z) by exact C.
          lia. }
    exact Hr.

  - (* i < k *)
    right. split; [ exact Hlt | ].
    assert (Hb : (k <=? i)%Z = false) by (apply Z.leb_gt; exact Hlt).
    assert (Hr : get_R_opt (|[ false ]| (t _[ i - k ])) rest = Some v)
      by (rewrite <- Hb; exact Hrest).
    eapply get_R_opt_iverson_false. exact Hr.
Qed.

Lemma lower_pATLexpr'_works n
    (ctx : list (ctx_elt2 (var_of result) interp_type_tagged))
    (e : pATLexpr' (var_of result) n) (e' : pATLexpr' interp_type_tagged n)
    (m : nat) (idxs0' : list value) :
  lo_zero e' ->
  wf_pATL_expr' ctx n e e' ->
  Forall2 (fun x y => map.get (context_of ctx) x = Some y) (seq 0 m) idxs0' ->
  (* Permutation (map fst (zctx ctx)) (seq 0 m) -> *)
  map fst (zctx ctx) = rev (seq 0 m) -> (* new hperm *)
  (forall k P depth tv,
     In {| ctx_elt_t := tensor_n k; ctx_elt_p1 := (P, depth); ctx_elt_p2 := tv |} ctx ->
     depth <= Datatypes.length idxs0') ->                      (* Hdepth *)
  (forall k P depth tv,
     In {| ctx_elt_t := tensor_n k; ctx_elt_p1 := (P, depth); ctx_elt_p2 := tv |} ctx ->
     complete_at P (firstn depth idxs0') tv) ->                (* Hcompl *)
  complete_at (blocks_prog.interp (lower_pATLexpr' e m true_rel)) idxs0'
              (interp_pATLexpr' e').
Proof.
  intros Hlz Hwf. revert m idxs0' Hlz.
  induction Hwf.
  - intros m idxs0' Hlz Hidxs Hfst Hdepth Hcompl.
  destruct Hlz as [Hlo Hbody].
  unfold complete_at. intros idxs val Hget.
  cbn [lower_pATLexpr'].
  cbn [interp_pATLexpr'] in Hget.
  simpl in Hget.
  rewrite Hlo in Hget.
  destruct idxs as [| i rest]; [cbn in Hget; discriminate |].
  destruct (get_R_opt_genr _ _ _ _ _ Hget) as [_ Hget'].
  destruct (ctx_extend_ok ctx m idxs0' i Hidxs Hfst Hdepth Hcompl)
    as (Hidx2 & Hfst2 & Hdepth2 & Hcompl2).
  pose proof (H2 m (itervarZ i) (S m) (idxs0' ++ [VZ i])
    (Hbody _) Hidx2 Hfst2 Hdepth2 Hcompl2) as IH.
  specialize (IH rest val Hget').
  replace (idxs0' ++ map VZ (i :: rest))
    with ((idxs0' ++ [VZ i]) ++ map VZ rest)
    by (rewrite <- app_assoc; reflexivity).
  exact IH.
  - admit.
  - intros m idxs0' Hlz Hmap Hrev Hlen Hcompl.
  simpl in Hlz.
  assert (Hnd : NoDup (map fst (zctx ctx)))
    by (rewrite Hrev; apply NoDup_rev; apply seq_NoDup).
  assert (Hg : expr.interp (context_of ctx) (lower_pBexpr' b1)
                           (Vbool (interp_pBexpr' b2)))
    by (eapply lower_pBexpr'_works; [exact H | exact (context_of_zctx ctx Hnd)]).
  unfold complete_at. intros idxs val Hget.
  cbn [interp_pATLexpr'] in Hget.
  pose proof (get_R_opt_length _ _ _ Hget) as Hd.
  cbn [lower_pATLexpr']. rewrite interp_LetIn. cbv beta.
  destruct (interp_pBexpr' b2) eqn:Hb; rewrite ?Hb in Hg, Hget.
  + (* guard true: rule 1 *)
    rewrite true_iverson in Hget.
    pose proof (IHHwf m idxs0' Hlz Hmap Hrev Hlen Hcompl idxs val Hget) as Hbody.
    destruct (block_subst_ok ctx m idxs0' idxs n (VR val) Hmap Hrev Hd)
      as (s & Hout & Hdim & Hx & Hext).
    eapply (block_rule_fires 0 _ _ _ s
      {| normal_fact.rel := block_rel.local 0;
         normal_fact.args := VR val :: idxs0' ++ map VZ idxs |}
      [ {| normal_fact.rel := block_rel.input (interp (lower_pATLexpr' body1 m true_rel));
           normal_fact.args := VR val :: idxs0' ++ map VZ idxs |};
        {| normal_fact.rel := block_rel.input true_rel;
           normal_fact.args := [Vbool true] |} ]).
    * simpl. left. reflexivity.
    * reflexivity.
    * split; [reflexivity |].
    constructor; [apply expr.interp_var; exact Hx | apply Forall2_app; [exact Hout | exact Hdim]].
    * constructor; [| constructor; [| constructor]].
      { split; [reflexivity |].
         constructor; [apply expr.interp_var; exact Hx | apply Forall2_app; [exact Hout | exact Hdim]]. }
      { split; [reflexivity |].
         constructor; [eapply expr.interp_subst_more; [exact Hext | exact Hg] | constructor]. }
    * constructor; [| constructor; [| constructor]];
        unfold inp_holds; simpl; [exact Hbody | reflexivity].
  + (* guard false: rule 2 *)
    apply get_R_opt_iverson_false in Hget. subst val.
    destruct (block_subst_ok ctx m idxs0' idxs n (VR 0%R) Hmap Hrev Hd)
      as (s & Hout & Hdim & _ & Hext).
    eapply (block_rule_fires 0 _ _ _ s
      {| normal_fact.rel := block_rel.local 0;
         normal_fact.args := VR 0%R :: idxs0' ++ map VZ idxs |}
      [ {| normal_fact.rel := block_rel.input true_rel;
           normal_fact.args := [Vbool true] |} ]).
    * simpl. right. left. reflexivity.
    * reflexivity.
    * split; [reflexivity |].
      constructor; [| apply Forall2_app; [exact Hout | exact Hdim]].
      eapply expr.interp_fun with (args' := [VZ 0]).
      -- constructor; [| constructor].
         eapply expr.interp_fun with (args' := []); [constructor | reflexivity].
      -- reflexivity.
    * constructor; [| constructor].
      split; [reflexivity |].
      constructor; [| constructor].
      eapply expr.interp_fun with (args' := [Vbool false]).
      -- constructor; [eapply expr.interp_subst_more; [exact Hext | exact Hg] | constructor].
      -- reflexivity.
    * constructor; [| constructor].
      unfold inp_holds; simpl; reflexivity.
  - intros m0 idxs0' Hlz Hmap Hrev Hlen Hcompl.
    simpl in Hlz.
    unfold complete_at.
    intros idxs val Hidxs.
    cbn [lower_pATLexpr'].
    simpl. destruct Hlz as [Hlz1 Hlz2].
    cbn [interp_pATLexpr'] in Hidxs.
    assert (Hl0 : Datatypes.length idxs0' = m0).
    { apply Forall2_length in Hmap. rewrite length_seq in Hmap. lia. }
    pose proof (IHHwf m0 idxs0' Hlz1 Hmap Hrev Hlen Hcompl) as IHv.
    set (P := interp (lower_pATLexpr' val1 m0 true_rel)) in *.
    apply (H0 (P, m0) (interp_pATLexpr' val2) m0 idxs0' (Hlz2 _)); try assumption.
    + (* depth for ext :: ctx *)
      intros k P' depth tv' [Hin | Hin]; [| exact (Hlen _ _ _ _ Hin)].
      apply (f_equal ctx_depth) in Hin. simpl in Hin. lia.
    + (* completeness for ext :: ctx *)
      intros k P' depth tv' [Hin | Hin]; [| exact (Hcompl _ _ _ _ Hin)].
      change (entry_complete idxs0'
          {| ctx_elt_t := tensor_n k; ctx_elt_p1 := (P', depth); ctx_elt_p2 := tv' |}).
      rewrite <- Hin.
      simpl.
      rewrite firstn_all2 by lia.
      exact IHv.
  - (* concat: a little long since claude wrote it ... *)
    intros m idxs0' Hlz Hmap Hrev Hlen Hcompl.
    simpl in Hlz. destruct Hlz as (Hlx & Hly & Hsize & sh & Hcx & Hcy).
    pose proof (IHHwf1 m idxs0' Hlx Hmap Hrev Hlen Hcompl) as IHx.
    pose proof (IHHwf2 m idxs0' Hly Hmap Hrev Hlen Hcompl) as IHy.
    unfold complete_at. intros idxs val Hget.
    cbn [interp_pATLexpr'] in Hget.
    pose proof (get_R_opt_length _ _ _ Hget) as Hd.          (* length idxs = S n *)
    destruct idxs as [| i rest]; [discriminate |].
    simpl in Hd. injection Hd as Hd.                          (* length rest = n *)
    destruct (block_subst_ok ctx m idxs0' (i :: rest) (S n) (VR val) Hmap Hrev
                ltac:(simpl; lia))
      as (s & Hout & Hdim & Hx & Hext).
    simpl in Hdim. inversion Hdim as [| ? ? ? ? Hi Hrestd]; subst.   (* split off index i *)
    cbn [lower_pATLexpr']. rewrite !interp_LetIn. cbv beta.
    set (len1 := Z.of_nat match get_block_size 0 (fun _ => (true_rel, 0)) x1 with [] => 0 | k :: _ => k end).
    assert (Hlen1 : len1 = Z.of_nat (Datatypes.length (interp_pATLexpr' x2))).
    { unfold len1.
      rewrite (get_block_size_wf _ _ _ _ Hwf1).   (* compiler-side x1 to source-side x2 *)
      rewrite Hsize. reflexivity. }
      eapply get_R_opt_concat in Hget; [ | exact Hcx | exact Hcy ].
      destruct Hget as [[Hlt Hgx] | [Hge Hgy]].
    + (* from x: rule 1 *)
      pose proof (IHx (i :: rest) val Hgx) as Hfact.
      eapply (block_rule_fires 0 _ _ _ s
        {| normal_fact.rel := block_rel.local 0;
          normal_fact.args := VR val :: idxs0' ++ map VZ (i :: rest) |}
        [ {| normal_fact.rel := block_rel.input (interp (lower_pATLexpr' x1 m true_rel));
            normal_fact.args := VR val :: idxs0' ++ map VZ (i :: rest) |};
          {| normal_fact.rel := block_rel.input true_rel;
            normal_fact.args := [Vbool true] |} ]).
      * simpl. left. reflexivity.
      * reflexivity.
      * split; [reflexivity |].
        constructor; [apply expr.interp_var; exact Hx |].
        apply Forall2_app; [exact Hout | constructor; assumption].
      * constructor; [| constructor; [| constructor]].
        -- split; [reflexivity |].
          constructor; [apply expr.interp_var; exact Hx |].
          apply Forall2_app; [exact Hout | constructor; assumption].
        -- split; [reflexivity |]. constructor; [| constructor].
          eapply expr.interp_fun with (args' := [VZ i; VZ len1]).
          ++ constructor; [exact Hi | constructor; [| constructor]].
              eapply expr.interp_fun with (args' := []); [constructor | reflexivity].
          ++ simpl. rewrite Hlen1. f_equal. f_equal.
              apply Z.ltb_lt. exact Hlt.
      * constructor; [| constructor; [| constructor]];
          unfold inp_holds; simpl; [exact Hfact | reflexivity].
    + (* from y: rule 2 *)
      pose proof (IHy _ val Hgy) as Hfact.
      eapply (block_rule_fires 0 _ _ _ s
        {| normal_fact.rel := block_rel.local 0;
          normal_fact.args := VR val :: idxs0' ++ map VZ (i :: rest) |}
        [ {| normal_fact.rel := block_rel.input (interp (lower_pATLexpr' y1 m true_rel));
            normal_fact.args := VR val :: idxs0' ++
                                map VZ ((i - Z.of_nat (Datatypes.length (interp_pATLexpr' x2)))%Z :: rest) |};
          {| normal_fact.rel := block_rel.input true_rel;
            normal_fact.args := [Vbool true] |} ]).
      * simpl. right. left. reflexivity.
      * reflexivity.
      * split; [reflexivity |].
        constructor; [apply expr.interp_var; exact Hx |].
        apply Forall2_app; [exact Hout | constructor; assumption].
      * constructor; [| constructor; [| constructor]].
        -- split; [reflexivity |].
          constructor; [apply expr.interp_var; exact Hx |].
          apply Forall2_app; [exact Hout |]. simpl. constructor; [| assumption].
          eapply expr.interp_fun with (args' := [VZ i; VZ len1]).
          ++ constructor; [exact Hi | constructor; [| constructor]].
              eapply expr.interp_fun with (args' := []); [constructor | reflexivity].
          ++ simpl. rewrite Hlen1. reflexivity.
        -- split; [reflexivity |]. constructor; [| constructor].
          eapply expr.interp_fun with (args' := [VZ len1; VZ i]).
          ++ constructor; [| constructor; [exact Hi | constructor]].
              eapply expr.interp_fun with (args' := []); [constructor | reflexivity].
          ++ simpl. rewrite Hlen1. f_equal. f_equal.
              apply Z.leb_le. exact Hge.
      * constructor; [| constructor; [| constructor]];
          unfold inp_holds; simpl; [exact Hfact | reflexivity]. 
  - (* Flatten *)
    intros m idxs0' Hlz Hmap Hrev Hlen Hcompl.        
    simpl in Hlz. destruct Hlz as (Hlz & Hb & sh & Hrows).
    pose proof (IHHwf m idxs0' Hlz Hmap Hrev Hlen Hcompl) as IHe.
    set (b := match get_block_size (itervarZ 0%Z) dummy_tensor expr2 with
              | _ :: b :: _ => b | _ => 0 end) in *.
    assert (Hlen2 :
      Z.of_nat (match block_size true_rel expr1 with _ :: b :: _ => b | _ => 0 end)
      = Z.of_nat b).
    { unfold block_size. rewrite (get_block_size_wf _ _ _ _ Hwf). reflexivity. }
    unfold complete_at. intros idxs val Hget.
    cbn [interp_pATLexpr'] in Hget.
    pose proof (get_R_opt_length _ _ _ Hget) as Hd.
    destruct idxs as [| k rest]; [discriminate |].
    simpl in Hd. injection Hd as Hd.    
    pose proof (get_R_opt_flatten _ _ _ _ _ _ Hb Hrows Hget) as Hget'.
    pose proof (IHe _ val Hget') as Hfact.
    destruct (block_subst_ok ctx m idxs0' (k :: rest) (S n) (VR val) Hmap Hrev
                ltac:(simpl; lia))
      as (s & Hout & Hdim & Hx & Hext).
    simpl in Hdim. inversion Hdim as [| ? ? ? ? Hk Hrestd]; subst.
    cbn [lower_pATLexpr']. rewrite interp_LetIn. cbv beta.
    rewrite Hlen2.
    eapply (block_rule_fires 0 _ _ _ s
      {| normal_fact.rel := block_rel.local 0;
        normal_fact.args := VR val :: idxs0' ++ map VZ (k :: rest) |}
      [ {| normal_fact.rel := block_rel.input (interp (lower_pATLexpr' expr1 m true_rel));
          normal_fact.args := VR val :: idxs0' ++
            map VZ ((k / Z.of_nat b)%Z :: (k mod Z.of_nat b)%Z :: rest) |} ]).
    + simpl. left. reflexivity.
    + reflexivity.
    + split; [reflexivity |].
      constructor; [apply expr.interp_var; exact Hx |].
      apply Forall2_app; [exact Hout | constructor; assumption].
    + constructor; [| constructor].
      split; [reflexivity |].
      constructor; [apply expr.interp_var; exact Hx |].
      apply Forall2_app; [exact Hout |]. simpl.
      constructor; [| constructor; [| assumption]].
      * eapply expr.interp_fun with (args' := [VZ k; VZ (Z.of_nat b)]);
          [constructor; [exact Hk | constructor; [| constructor]] | reflexivity].
        eapply expr.interp_fun with (args' := []); [constructor | reflexivity].
      * eapply expr.interp_fun with (args' := [VZ k; VZ (Z.of_nat b)]);
          [constructor; [exact Hk | constructor; [| constructor]] | reflexivity].
        eapply expr.interp_fun with (args' := []); [constructor | reflexivity].
    + constructor; [| constructor].
      unfold inp_holds; simpl. exact Hfact.
- (* Split *)
  intros m idxs0' Hlz Hmap Hrev Hlen Hcompl.
  simpl in Hlz. destruct Hlz as (Hlz & Hkev & Hkpos & Hsize).
  pose proof (IHHwf m idxs0' Hlz Hmap Hrev Hlen Hcompl) as IHe.
  set (K := interp_pZexpr' k2) in *.
  set (L := Z.of_nat (Datatypes.length (interp_pATLexpr' e2))) in *.
  (* the compiler's k' and len are the real ones *)
  assert (Hk' : Z.of_nat (Z.to_nat (match eval_pZexpr'_total k1 with
                                  | Some kz => kz | None => 0%Z end)) = K).
{ assert (E : eval_pZexpr'_total k1 = Some K).
  { etransitivity; [exact (eval_total_wf _ _ _ H) | exact Hkev]. }
  rewrite E. lia. }
  assert (Hlen' : Z.of_nat (match block_size true_rel e1 with
                            | d :: _ => d | [] => 0 end) = L).
  { unfold block_size. rewrite (get_block_size_wf _ _ _ _ Hwf), Hsize. reflexivity. }
  unfold complete_at. intros idxs val Hget.
  cbn [interp_pATLexpr'] in Hget.
  pose proof (get_R_opt_length _ _ _ Hget) as Hd.
  destruct idxs as [| i [| j rest]]; [discriminate | discriminate |].
  simpl in Hd. injection Hd as Hd.                       (* length rest = n *)
  destruct (block_subst_ok ctx m idxs0' (i :: j :: rest) (S (S n)) (VR val)
              Hmap Hrev ltac:(simpl; lia))
    as (s & Hout & Hdim & Hx & Hext).
  simpl in Hdim.
  inversion Hdim as [| ? ? ? ? Hi Hdim1]; subst.
  inversion Hdim1 as [| ? ? ? ? Hj Hrestd]; subst.
  cbn [lower_pATLexpr']. rewrite interp_LetIn. cbv beta.
  rewrite Hk', Hlen'.
  (* small helper for literals *)
  assert (Hlit : forall z, expr.interp s (expr.app (fn_Lit z) []) (VZ z))
    by (intros z; eapply expr.interp_fun with (args' := []); [constructor | reflexivity]).
  destruct (get_R_opt_split K _ i j rest val Hkpos Hget)
    as [[Hin Hget'] | [Hpad [-> [Hrow Hcol]]]].
  + (* real entry: rule 1 *)
    pose proof (IHe _ val Hget') as Hfact.
    eapply (block_rule_fires 0 _ _ _ s
      {| normal_fact.rel := block_rel.local 0;
         normal_fact.args := VR val :: idxs0' ++ map VZ (i :: j :: rest) |}
      [ {| normal_fact.rel := block_rel.input (interp (lower_pATLexpr' e1 m true_rel));
           normal_fact.args := VR val :: idxs0' ++ map VZ ((i * K + j)%Z :: rest) |};
        {| normal_fact.rel := block_rel.input true_rel;
           normal_fact.args := [Vbool true] |} ]).
    * simpl. left. reflexivity.
    * reflexivity.
    * split; [reflexivity |].
      constructor; [apply expr.interp_var; exact Hx |].
      apply Forall2_app; [exact Hout | exact Hdim ].
    * constructor; [| constructor; [| constructor]].
      -- (* value hypothesis: row*K + col *)
        split; [reflexivity |].
        constructor; [apply expr.interp_var; exact Hx |].
        apply Forall2_app; [exact Hout |]. simpl.
        constructor; [| exact Hrestd].
        eapply expr.interp_fun with (args' := [VZ (i * K); VZ j]); [| reflexivity].
        constructor; [| constructor; [exact Hj | constructor]].
        eapply expr.interp_fun with (args' := [VZ i; VZ K]); [| reflexivity].
        constructor; [exact Hi | constructor; [apply Hlit | constructor]].
      -- (* bound check is true: not (row = L/K && pad <= col) *)
         split; [reflexivity |]. constructor; [| constructor].
         eapply expr.interp_fun with (args' := [Vbool ((i =? L / K) && (L mod K <=? j))%Z]).
         ++ constructor; [| constructor].
            eapply expr.interp_fun with
              (args' := [Vbool (i =? L / K)%Z; Vbool (L mod K <=? j)%Z]); [| reflexivity].
            constructor.
            ** eapply expr.interp_fun with (args' := [VZ i; VZ (L / K)]); [| reflexivity].
                constructor; [exact Hi | constructor; [apply Hlit | constructor]].
            ** constructor; [| constructor].
               eapply expr.interp_fun with (args' := [VZ (L mod K); VZ j]); [| reflexivity].
                constructor; [apply Hlit | constructor; [exact Hj | constructor ]].
         ++ simpl. f_equal. f_equal.
            destruct (Z.eqb_spec i (L / K)) as [-> | ]; simpl; [| reflexivity].
            pose proof (Z.div_mod L K ltac:(lia)).
            apply Bool.negb_true_iff, Z.leb_gt. nia.
    * constructor; [| constructor; [| constructor]];
        unfold inp_holds; simpl; [exact Hfact | reflexivity].
  + (* padding: rule 2, value 0 *)
    eapply (block_rule_fires 0 _ _ _ s
      {| normal_fact.rel := block_rel.local 0;
         normal_fact.args := VR 0%R :: idxs0' ++ map VZ (i :: j :: rest) |}
      [ {| normal_fact.rel := block_rel.input true_rel;
           normal_fact.args := [Vbool true] |} ]).
    * simpl. right. left. reflexivity.
    * reflexivity.
    * split; [reflexivity |].
      constructor.
      -- eapply expr.interp_fun with (args' := [VZ 0]); [repeat constructor; apply Hlit | reflexivity].
      -- apply Forall2_app; [exact Hout |]. simpl.
         constructor; [rewrite Hrow; apply Hlit | constructor; [exact Hj | assumption]].
    * constructor; [| constructor].
      split; [reflexivity |]. constructor; [| constructor].
      eapply expr.interp_fun with (args' := [VZ (L mod K)%Z; VZ j]%list).
      { constructor; [apply Hlit | constructor; [exact Hj | constructor]]. }
      { simpl. f_equal. f_equal. apply Z.leb_le. exact Hcol. }
    * constructor; [| constructor].
      unfold inp_holds; simpl; reflexivity.
- (* Transpose *)
  intros m idxs0' Hlz Hmap Hrev Hlen Hcompl.
  simpl in Hlz. destruct Hlz as (Hlz & b & s & Hcons).
  pose proof (IHHwf m idxs0' Hlz Hmap Hrev Hlen Hcompl) as IHe.
  unfold complete_at. intros idxs val Hget.
  cbn [interp_pATLexpr'] in Hget.
  pose proof (get_R_opt_length _ _ _ Hget) as Hd.
  destruct idxs as [| i [| j rest]]; [discriminate | discriminate |].
  simpl in Hd. injection Hd as Hd.
  pose proof (IHe _ val (get_R_opt_transpose _ _ _ _ _ _ _ Hcons Hget)) as Hfact.
  destruct (block_subst_ok ctx m idxs0' (i :: j :: rest) (S (S n)) (VR val)
              Hmap Hrev ltac:(simpl; lia))
    as (s' & Hout & Hdim & Hx & Hext).
  simpl in Hdim.
  inversion Hdim as [| ? ? ? ? Hi Hdim1]; subst.
  inversion Hdim1 as [| ? ? ? ? Hj Hrestd]; subst.
  cbn [lower_pATLexpr']. rewrite interp_LetIn. cbv beta.
  eapply (block_rule_fires 1 _ _ _ s'
    {| normal_fact.rel := block_rel.local 1;
       normal_fact.args := VR val :: idxs0' ++ map VZ (i :: j :: rest) |}
    [ {| normal_fact.rel := block_rel.input (interp (lower_pATLexpr' e1 m true_rel));
         normal_fact.args := VR val :: idxs0' ++ map VZ (j :: i :: rest) |} ]).
  + simpl. left. reflexivity.
  + reflexivity.
  + (* conclusion: i, j in order *)
    split; [reflexivity |].
    constructor; [apply expr.interp_var; exact Hx |].
    apply Forall2_app; [exact Hout | exact Hdim].
  + (* hypothesis: j, i swapped *)
    constructor; [| constructor].
    split; [reflexivity |].
    constructor; [apply expr.interp_var; exact Hx |].
    apply Forall2_app; [exact Hout |]. simpl.
    constructor; [exact Hj | constructor; [exact Hi | exact Hrestd]].
  + constructor; [| constructor].
    unfold inp_holds; simpl. exact Hfact.
- (* truncr *)
intros m idxs0' Hlz Hmap Hrev Hlen Hcompl.
  simpl in Hlz.
  pose proof (IHHwf m idxs0' Hlz Hmap Hrev Hlen Hcompl) as IHe.
  unfold complete_at. intros idxs val Hget.
  cbn [interp_pATLexpr'] in Hget.
  cbn [lower_pATLexpr'].
  exact (IHe idxs val (get_R_opt_truncr _ _ _ _ Hget)).
- (* Truncl *)
intros m idxs0' Hlz Hmap Hrev Hlen Hcompl.
  simpl in Hlz. destruct Hlz as (Hlz & Hkev & Hknn).
  pose proof (IHHwf m idxs0' Hlz Hmap Hrev Hlen Hcompl) as IHe.
  set (K := interp_pZexpr' z2) in *.
  assert (Hk' : Z.of_nat (Z.to_nat (match eval_pZexpr'_total z1 with
                                    | Some kz => kz | None => 0%Z end)) = K).
  { assert (E : eval_pZexpr'_total z1 = Some K).
    { etransitivity; [exact (eval_total_wf _ _ _ H) | exact Hkev]. }
    rewrite E. lia. }
  unfold complete_at. intros idxs val Hget.
  cbn [interp_pATLexpr'] in Hget.
  pose proof (get_R_opt_length _ _ _ Hget) as Hd.
  destruct idxs as [| i rest]; [discriminate |].
  simpl in Hd. injection Hd as Hd.
  pose proof (IHe _ val (get_R_opt_truncl _ _ _ _ _ Hknn Hget)) as Hfact.
  destruct (block_subst_ok ctx m idxs0' (i :: rest) (S n) (VR val)
              Hmap Hrev ltac:(simpl; lia))
    as (s & Hout & Hdim & Hx & Hext).
  simpl in Hdim. inversion Hdim as [| ? ? ? ? Hi Hrestd]; subst.
  assert (Hlit : forall z, expr.interp s (expr.app (fn_Lit z) nil) (VZ z))
    by (intros z; eapply expr.interp_fun with (args' := nil); [constructor | reflexivity]).
  cbn [lower_pATLexpr']. rewrite interp_LetIn. cbv beta.
  rewrite Hk'.
  eapply (block_rule_fires 0 _ _ _ s
    {| normal_fact.rel := block_rel.local 0;
       normal_fact.args := VR val :: idxs0' ++ map VZ (i :: rest) |}
    [ {| normal_fact.rel := block_rel.input (interp (lower_pATLexpr' e1 m true_rel));
         normal_fact.args := VR val :: idxs0' ++ map VZ ((K + i)%Z :: rest) |} ]).
  + simpl. left. reflexivity.
  + reflexivity.
  + split; [reflexivity |].
    constructor; [apply expr.interp_var; exact Hx |].
    apply Forall2_app; [exact Hout | exact Hdim].
  + constructor; [| constructor].
    split; [reflexivity |].
    constructor; [apply expr.interp_var; exact Hx |].
    apply Forall2_app; [exact Hout |]. simpl.
    constructor; [| exact Hrestd].
    eapply expr.interp_fun with (args' := VZ K :: VZ i :: nil).
    { constructor; [apply Hlit | constructor; [exact Hi | constructor]]. }
    { reflexivity. }
  + constructor; [| constructor].
    unfold inp_holds; simpl. exact Hfact.
- (* Padr *)
  intros m idxs0' Hlz Hmap Hrev Hlen Hcompl.
  simpl in Hlz. destruct Hlz as (Hlz & Hsize).
  pose proof (IHHwf m idxs0' Hlz Hmap Hrev Hlen Hcompl) as IHe.
  set (L := Z.of_nat (Datatypes.length (interp_pATLexpr' e2))) in *.
  assert (Hlen' : Z.of_nat (match block_size true_rel e1 with
                            | d :: _ => d | [] => 0 end) = L).
  { unfold block_size. rewrite (get_block_size_wf _ _ _ _ Hwf), Hsize. reflexivity. }
  unfold complete_at. intros idxs val Hget.
  cbn [interp_pATLexpr'] in Hget.
  pose proof (get_R_opt_length _ _ _ Hget) as Hd.
  destruct idxs as [| i rest]; [discriminate |].
  simpl in Hd. injection Hd as Hd.
  destruct (block_subst_ok ctx m idxs0' (i :: rest) (S n) (VR val)
              Hmap Hrev ltac:(simpl; lia))
    as (s & Hout & Hdim & Hx & Hext).
  simpl in Hdim. inversion Hdim as [| ? ? ? ? Hi Hrestd]; subst.
  assert (Hlit : forall z, expr.interp s (expr.app (fn_Lit z) nil) (VZ z))
    by (intros z; eapply expr.interp_fun with (args' := nil); [constructor | reflexivity]).
  cbn [lower_pATLexpr']. rewrite interp_LetIn. cbv beta.
  rewrite Hlen'.
  destruct (get_R_opt_padr _ _ _ _ _ Hget) as [[Hlt Hget'] | [Hge ->]].
  + (* real entry: rule 1 *)
    pose proof (IHe _ val Hget') as Hfact.
    eapply (block_rule_fires 0 _ _ _ s
      {| normal_fact.rel := block_rel.local 0;
         normal_fact.args := VR val :: idxs0' ++ map VZ (i :: rest) |}
      [ {| normal_fact.rel := block_rel.input (interp (lower_pATLexpr' e1 m true_rel));
           normal_fact.args := VR val :: idxs0' ++ map VZ (i :: rest) |};
        {| normal_fact.rel := block_rel.input true_rel;
           normal_fact.args := Vbool true :: nil |} ]).
    * simpl. left. reflexivity.
    * reflexivity.
    * split; [reflexivity |].
      constructor; [apply expr.interp_var; exact Hx |].
      apply Forall2_app; [exact Hout | exact Hdim].
    * constructor; [| constructor; [| constructor]].
      -- split; [reflexivity |].
         constructor; [apply expr.interp_var; exact Hx |].
         apply Forall2_app; [exact Hout | exact Hdim].
      -- split; [reflexivity |]. constructor; [| constructor].
         eapply expr.interp_fun with (args' := VZ i :: VZ L :: nil).
          ** constructor; [exact Hi | constructor; [apply Hlit | constructor]].
          ** simpl.
            replace (i <? L)%Z with true by (symmetry; apply Z.ltb_lt; exact Hlt).
            reflexivity.
    * constructor; [| constructor; [| constructor]];
        unfold inp_holds; simpl; [exact Hfact | reflexivity].
  + (* padding: rule 2, value 0 *)
    eapply (block_rule_fires 0 _ _ _ s
      {| normal_fact.rel := block_rel.local 0;
         normal_fact.args := VR 0%R :: idxs0' ++ map VZ (i :: rest) |}
      [ {| normal_fact.rel := block_rel.input true_rel;
           normal_fact.args := Vbool true :: nil |} ]).
    * simpl. right. left. reflexivity.
    * reflexivity.
    * (* conclusion: VR 0, outer indices, i :: rest *)
  split; [reflexivity |].
  simpl. constructor.
  -- eapply expr.interp_fun with (args' := VZ 0 :: nil).
     ++ constructor; [apply Hlit | constructor].
     ++ reflexivity.
  -- apply Forall2_app; [exact Hout | exact Hdim].
  * (* hypothesis: L <= i, so the guard is true *)
    constructor; [| constructor].
    split; [reflexivity |]. constructor; [| constructor].
    eapply expr.interp_fun with (args' := VZ L :: VZ i :: nil).
    -- constructor; [apply Hlit | constructor; [exact Hi | constructor]].
    -- simpl.
      replace (L <=? i)%Z with true by (symmetry; apply Z.leb_le; exact Hge).
      reflexivity.
  * (* the one input fact is true_rel *)
    constructor; [| constructor].
    unfold inp_holds; simpl; reflexivity.
- (* Padl *)
  intros m idxs0' Hlz Hmap Hrev Hlen Hcompl.
  simpl in Hlz. destruct Hlz as (Hlz & Hkev & Hknn).
  pose proof (IHHwf m idxs0' Hlz Hmap Hrev Hlen Hcompl) as IHe.
  set (K := interp_pZexpr' z2) in *.
  assert (Hk' : Z.of_nat (Z.to_nat (match eval_pZexpr'_total z1 with
                                    | Some kz => kz | None => 0%Z end)) = K).
  { assert (E : eval_pZexpr'_total z1 = Some K).
    { etransitivity; [exact (eval_total_wf _ _ _ H) | exact Hkev]. }
    rewrite E. apply Znat.Z2Nat.id. exact Hknn. }
  unfold complete_at. intros idxs val Hget.
  cbn [interp_pATLexpr'] in Hget.
  pose proof (get_R_opt_length _ _ _ Hget) as Hd.
  destruct idxs as [| i rest]; [discriminate |].
  simpl in Hd. injection Hd as Hd.
  destruct (block_subst_ok ctx m idxs0' (i :: rest) (S n) (VR val)
              Hmap Hrev ltac:(simpl; lia))
    as (s & Hout & Hdim & Hx & Hext).
  simpl in Hdim. inversion Hdim as [| ? ? ? ? Hi Hrestd]; subst.
  assert (Hlit : forall z, expr.interp s (expr.app (fn_Lit z) nil) (VZ z))
    by (intros z; eapply expr.interp_fun with (args' := nil); [constructor | reflexivity]).
  cbn [lower_pATLexpr']. rewrite interp_LetIn. cbv beta.
  rewrite Hk'.
  destruct (get_R_opt_padl _ _ _ _ _ Hknn Hget) as [[Hge Hget'] | [Hlt ->]].
  + (* real entry: rule 1, reads index i - K *)
    pose proof (IHe _ val Hget') as Hfact.
    eapply (block_rule_fires 0 _ _ _ s
      {| normal_fact.rel := block_rel.local 0;
         normal_fact.args := VR val :: idxs0' ++ map VZ (i :: rest) |}
      [ {| normal_fact.rel := block_rel.input (interp (lower_pATLexpr' e1 m true_rel));
           normal_fact.args := VR val :: idxs0' ++ map VZ ((i - K)%Z :: rest) |};
        {| normal_fact.rel := block_rel.input true_rel;
           normal_fact.args := Vbool true :: nil |} ]).
    * simpl. left. reflexivity.
    * reflexivity.
    * split; [reflexivity |].
      constructor; [apply expr.interp_var; exact Hx |].
      apply Forall2_app; [exact Hout | exact Hdim].
    * constructor; [| constructor; [| constructor]].
      -- (* input fact at i - K *)
         split; [reflexivity |].
         constructor; [apply expr.interp_var; exact Hx |].
         apply Forall2_app; [exact Hout |]. simpl.
         constructor; [| exact Hrestd].
         eapply expr.interp_fun with (args' := VZ i :: VZ K :: nil).
         ++ constructor; [exact Hi | constructor; [apply Hlit | constructor]].
         ++ reflexivity.
      -- (* guard: K <= i *)
         split; [reflexivity |]. constructor; [| constructor].
         eapply expr.interp_fun with (args' := VZ K :: VZ i :: nil).
         ++ constructor; [apply Hlit | constructor; [exact Hi | constructor]].
         ++ simpl.
            replace (K <=? i)%Z with true by (symmetry; apply Z.leb_le; exact Hge).
            reflexivity.
    * constructor; [| constructor; [| constructor]];
        unfold inp_holds; simpl; [exact Hfact | reflexivity].
  + (* padding: rule 2, value 0 *)
    eapply (block_rule_fires 0 _ _ _ s
      {| normal_fact.rel := block_rel.local 0;
         normal_fact.args := VR 0%R :: idxs0' ++ map VZ (i :: rest) |}
      [ {| normal_fact.rel := block_rel.input true_rel;
           normal_fact.args := Vbool true :: nil |} ]).
    * simpl. right. left. reflexivity.
    * reflexivity.
    * split; [reflexivity |].
      simpl. constructor.
      -- eapply expr.interp_fun with (args' := VZ 0 :: nil).
         ++ constructor; [apply Hlit | constructor].
         ++ reflexivity.
      -- apply Forall2_app; [exact Hout | exact Hdim].
    * (* guard: i < K *)
      constructor; [| constructor].
      split; [reflexivity |]. constructor; [| constructor].
      eapply expr.interp_fun with (args' := VZ i :: VZ K :: nil).
      -- constructor; [exact Hi | constructor; [apply Hlit | constructor]].
      -- simpl.
         replace (i <? K)%Z with true by (symmetry; apply Z.ltb_lt; exact Hlt).
         reflexivity.
    * constructor; [| constructor].
      unfold inp_holds; simpl; reflexivity.
- (* Scalar *)
  intros m idxs0' Hlz Hmap Hrev Hlen Hcompl.
  simpl in Hlz.                                   (* Hlz : gets_in_range s2 *)
  (* the scalar lemma's two context premises, both from Hrev *)
  assert (Hnd : NoDup (map fst (zctx ctx)))
    by (rewrite Hrev; apply NoDup_rev; apply seq_NoDup).
  assert (Hnone : forall k : nat, m <= k -> map.get (@context_of result ctx) k = None).
  { intros k Hk. unfold context_of.
    eapply Map.get_of_list_not_In; try exact context_ok.
    intro Hin.
    (* k is a key of untag_zctx (zctx ctx) ... *)
    apply in_map_iff in Hin as ([k' v'] & Hk' & Hin). simpl in Hk'. subst k'.
    unfold untag_zctx in Hin.
    apply in_map_iff in Hin as ([a b] & E & Hin).
    assert (a = k) by (inversion E; reflexivity). subst a.
    (* ... so k is a key of zctx ctx, which Hrev says is below m *)
    assert (Hk2 : In k (map fst (zctx ctx))) by exact (in_map fst _ (k, b) Hin).
    rewrite Hrev, <- in_rev, in_seq in Hk2. lia. }
  (* a scalar has only the empty index list, and its value is interp s2 *)
  unfold complete_at. intros idxs val Hget.
  cbn [interp_pATLexpr'] in Hget.
  destruct idxs as [| ? ?]; [| cbn in Hget; discriminate].
  cbn in Hget. assert (Hv : interp_pSexpr' s2 = val) by congruence. subst val.
  (* run the scalar compiler *)
  cbn [lower_pATLexpr'].
  destruct (lower_pSexpr' m m s1) as [[dexpr hyps] nv] eqn:Hlow.
  destruct (lower_pSexpr'_correct _ ctx s1 s2 m idxs0' m dexpr hyps nv
              H Hlz Hmap Hlow Hnone Hnd)
    as (hyps' & substn & Hle & Hdom & Hint & Htruth & Hexpr).
  eapply (block_rule_fires nv _ _ _ (map.putmany substn (context_of ctx))
    {| normal_fact.rel := block_rel.local nv;
       normal_fact.args := VR (interp_pSexpr' s2) :: idxs0' ++ map VZ nil |}
    hyps').
  + simpl. left. reflexivity.
  + reflexivity.
  + (* conclusion: value, then the outer indices *)
    split; [reflexivity |].
    simpl. rewrite app_nil_r.
    constructor; [exact Hexpr |].
    apply interp_vars_putmany. exact Hmap.
  + (* the hypothesis clauses: straight from the scalar lemma *)
    exact Hint.
  + (* each hypothesis fact is an input fact, by Hcompl *)
    eapply Forall_impl; [| exact Htruth].
    intros hyp' Hh. cbv beta in Hh.
    destruct Hh as (v & k & depth & tv & idx_vals & Hin & Hrel & Hrange &
                val_arg & idx_args & Hargs & Hidx & Hval).
    destruct hyp' as [rel args]. simpl in *. subst rel args val_arg.
    assert (E : idx_args = map VZ idx_vals).
    { clear - Hidx. induction Hidx; simpl; congruence. }
    subst idx_args.
    unfold inp_holds. simpl.
    exact (Hcompl _ _ _ _ Hin idx_vals _ Hrange).


Admitted.

Theorem lower_pATLexpr'_works_efficient n (e : pATLexpr' (var_of result) n)
  (e' : pATLexpr' interp_type_tagged n) :
  lo_zero e' ->
  wf_pATL_expr' [] n e e' ->
  complete_at (blocks_prog.interp (lower_pATLexpr' e 0 true_rel)) [] (interp_pATLexpr' e').
Proof.
intros Hlz Hwf. apply lower_pATLexpr'_works with (ctx := []).
- apply Hlz.
- apply Hwf.
- simpl. constructor.
- simpl. reflexivity.
- simpl. intros k result depth Hdim Hf. exfalso. apply Hf.
- intros k P depth tv Hctx. simpl in Hctx. exfalso. apply Hctx.
Qed.

(* see TensorAdd.v *)
(* see Reify.v - prove string spec *)
Definition add A B C D (m1 m2 : (list (list (list (list R))))) :=
    GEN [ i < A ]
      GEN [ j < C ]
      GEN [ k < B ]
      GEN [ l < D ]
      (m1 _[i;j;k;l] + m2 _[i;j;k;l])%R.



End __.
