From Stdlib Require Import Reals.Reals.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Lists.List.
From Stdlib Require Import micromega.Lia.
From Stdlib Require Import Logic.FunctionalExtensionality.
From Stdlib Require Import Program.Equality.

From ATL Require Import ATL Div Common.

From Datalog Require Import Datalog Tactics Blocks.
From Inferpad Require Import ATLPhoas TensorToResult.

From coqutil Require Import Map.Interface Map.Properties Tactics.


Import ListNotations.

Fixpoint pZexpr_no_vars {var} (e : pZexpr var) : Prop :=
  match e with
  | ZBop _ x y => pZexpr_no_vars x /\ pZexpr_no_vars y
  | ZVar _ => False
  | ZZ0 | ZZpos _ | ZZneg _ | ZZ_of_nat _ => True
  | ZZopp x => pZexpr_no_vars x
  end.


Fixpoint expr_to_sexpr'_ok {var} (e : pATLexpr var 0) : Prop :=
  match e with
  | ATLPhoas.SBop _ x y => expr_to_sexpr'_ok x /\ expr_to_sexpr'_ok y
  | ATLPhoas.SIZR _ => True
  | ATLPhoas.Get _ _ => True
  | _ => False
  end.

Fixpoint sizeof_prop {var n} (sizeof_var : var tZ -> option Z) (e : pATLexpr var n) (sz : list nat) : Prop :=
  let sizeof_prop := fun {n} => @sizeof_prop var n sizeof_var in
  match e with
  | Gen lo hi body =>
      exists lo' hi' sz',
      sizeof_pZexpr sizeof_var lo = Some lo' /\
        sizeof_pZexpr sizeof_var hi = Some hi' /\
        let n := Z.to_nat (hi' - lo') in
        sz = n :: sz' /\ 0 < n /\ forall x, sizeof_prop (body x) sz'
  | Sum lo hi body =>
      forall x, sizeof_prop (body x) sz
  | Guard p body =>
      sizeof_prop body sz
  | Lbind e1 e2 =>
      exists sz',
      sizeof_prop e1 sz' /\ forall x, sizeof_prop (e2 x) sz
  | Concat x y =>
      exists nx ny sz',
      sizeof_prop x (nx :: sz') /\ sizeof_prop y (ny :: sz') /\ sz = (nx + ny :: sz')
  | Flatten e =>
      exists a b sz',
      sizeof_prop e (a :: b :: sz') /\ sz = a * b :: sz'
  | Split k e =>
      exists a sz' k',
      sizeof_prop e (a :: sz') /\
        sizeof_pZexpr sizeof_var k = Some k' /\
        0 < Z.to_nat k' /\
        sz = a //n (Z.to_nat k') :: Z.to_nat k' :: sz'
  | Transpose e =>
      exists a b sz',
      sizeof_prop e (a :: b :: sz') /\ sz = b :: a :: sz'
  | Truncr n e | Truncl n e =>
                   exists m sz' n',
                   sizeof_prop e (m :: sz') /\
                     sizeof_pZexpr sizeof_var n = Some n' /\
                     Z.to_nat n' < m /\ sz = m - Z.to_nat n' :: sz'
  | Padr n e =>
      exists m sz' n',
      sizeof_prop e (m :: sz') /\
        sizeof_pZexpr sizeof_var n = Some n' /\
        sz = m + Z.to_nat n' :: sz'
  | Padl n e =>
      exists m sz' n',
      sizeof_prop e (m :: sz') /\
        sizeof_pZexpr sizeof_var n = Some n' /\
        sz = (Z.to_nat n' + m :: sz')
  | @Var _ n _ => sz = [] /\ n = O
  | @Get _ n v idxs =>
      length idxs = n /\ sz = [] /\
        match v with
        | Var _ => True
        | _ => False
        end
  | SBop _ x y =>
    sz = [] /\ sizeof_prop x [] /\ sizeof_prop y [] /\
    expr_to_sexpr'_ok x /\ expr_to_sexpr'_ok y
  | SIZR x => sz = [] /\ pZexpr_no_vars x
  end.

Inductive pZexpr' {var : Type} : Type :=
  | ZBop : Zbop -> pZexpr' -> pZexpr' -> pZexpr'
  | ZVar : var -> pZexpr'
  | ZLit : Z -> pZexpr'
  | Zopp : pZexpr' -> pZexpr'.
Arguments pZexpr' : clear implicits.

Inductive pATL_Sexpr' {var : type -> Type} : Type :=
| Get : forall n : nat, var (tensor_n n) -> list (pZexpr' (var tZ)) -> pATL_Sexpr'
| SBop : Sbop -> pATL_Sexpr' -> pATL_Sexpr' -> pATL_Sexpr'
| SLit : Z -> pATL_Sexpr'.
Arguments pATL_Sexpr' : clear implicits.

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

Fixpoint lower_pBexpr {var} (e : pBexpr var) : pBexpr' var :=
  match e with
  | ATLPhoas.BAnd x y => BAnd (lower_pBexpr x) (lower_pBexpr y)
  | ATLPhoas.BBop b x y => BBop b (lower_pZexpr x) (lower_pZexpr y)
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
