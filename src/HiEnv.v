From Coq Require Import FunInd FMaps FMapAVL OrderedType ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat ssrint eqtype seq.
From simplssrlib Require Import MathCompCompat.
From simplssrlib Require Import Types SsrOrder FSets FMaps Tactics Var Store.
From firrtl Require Import Env Firrtl.


Set Implicit Arguments.
Unset Strict Implicit.
Import Prenex Implicits.




(****** Aggregate type ******)

Section Ftype.

(* Variable var : eqType. *)

(* flipped direction for subfields *)
Inductive fflip : Type := Flipped | Nflip.

(* flipped direction type equality is decidable *)
Lemma fflip_eq_dec (x y : fflip) : {x = y} + {x <> y}.
  Proof. decide equality. Qed.

(* Boolean equality of flipped direction type *)
Definition fflip_eqn (x y : fflip) : bool :=
  match x, y with
  | Flipped, Flipped | Nflip, Nflip => true
  | _, _ => false
  end.

(* reflection predicate for flipped direction type *)
Lemma fflip_eqP : forall (x y : fflip), reflect (x = y) (fflip_eqn x y).
  Proof.
    destruct x, y ; simpl fflip_eqn ;
          try (apply ReflectF ; discriminate) ;
          try (apply ReflectT ; reflexivity).
  Qed.

(* eqType for flipped direction type *)
Definition fflip_eqMixin := EqMixin fflip_eqP.
Canonical fflip_eqType := Eval hnf in EqType fflip fflip_eqMixin.

Inductive ftype : Type :=
| Gtyp : fgtyp -> ftype
| Atyp : ftype -> nat -> ftype
| Btyp : ffield -> ftype

with ffield : Type :=
| Fnil : ffield
| Fflips : var -> fflip -> ftype -> ffield -> ffield
.

(* is passive type *)
Fixpoint is_passive (t : ftype) : bool :=
  match t with
  | Gtyp t => true
  | Atyp t _ => is_passive t
  | Btyp fs => is_passive_fields fs
  end
with is_passive_fields (fs : ffield) : bool :=
       match fs with
       | Fnil => true
       | Fflips _ Nflip t fs => is_passive t && (is_passive_fields fs)
       | Fflips _ Flipped t fs => false
       end.

(* Equality of types *)

Lemma ftype_eq_dec (x y : ftype) : {x = y} + {x <> y}
with ffield_eq_dec (fx fy : ffield) : {fx = fy} + {fx <> fy}.
Proof.
  decide equality. apply fgtyp_eq_dec. apply Nat.eq_dec.
  decide equality.
  decide equality. apply N.eq_dec.
Qed.

Fixpoint ftype_eqn (x y : ftype) : bool :=
  match x, y with
  | Gtyp tx, Gtyp ty => fgtyp_eqn tx ty
  | Atyp tx nx, Atyp ty ny => ftype_eqn tx ty && (nx == ny)
  | Btyp fx, Btyp fy => ffield_eqn fx fy
  | _, _ => false
  end
with ffield_eqn (f1 f2 : ffield) : bool :=
       match  f1, f2 with
       | Fnil, Fnil => true
       | Fflips v1 Nflip t1 fs1, Fflips v2 Nflip t2 fs2
         => (v1 == v2) && ftype_eqn t1 t2 && ffield_eqn fs1 fs2
       | Fflips v1 Flipped t1 fs1, Fflips v2 Flipped t2 fs2
         => (v1 == v2) && ftype_eqn t1 t2 && ffield_eqn fs1 fs2
       | _, _ => false
       end.

Notation "x =? y" := (ftype_eqn x y).

Lemma ftype_eqn_refl (x : ftype) : x =? x
with ffield_eqn_refl (fx : ffield) : ffield_eqn fx fx.
Proof.
* clear ftype_eqn_refl.
  induction x ; simpl ; try done.
  + apply fgtyp_eqn_refl.
  + rewrite IHx andTb eq_refl //.
* clear ffield_eqn_refl.
  induction fx ; simpl ; try done.
  destruct f.
  + 1,2: rewrite IHfx andbT (ftype_eqn_refl f0) andbT eq_refl //.
Qed.

Lemma ftype_eqn_eq (x y : ftype) : x =? y <-> x = y
with ffield_eqn_eq (fx fy : ffield) : ffield_eqn fx fy <-> fx = fy.
Proof.
* clear ftype_eqn_eq.
  split ; last by (intro ; rewrite H ; apply ftype_eqn_refl).
  revert x y ; induction x, y ; simpl ; try done.
  + generalize (fgtyp_eq_dec f f0) ; intro.
    destruct H ; first by (rewrite e ; intro ; reflexivity).
    intro ; apply fgtyp_eqn_eq in H ; contradiction.
  + intro ; move /andP : H => [H /eqP H0].
    apply IHx in H.
    rewrite H H0 ; by reflexivity.
  + intro ; apply ffield_eqn_eq in H.
    rewrite H ; by reflexivity.
* clear ffield_eqn_eq.
  split ; last by (intro ; rewrite H ; apply ffield_eqn_refl).
  revert fx fy ; induction fx, fy ; simpl ; try done.
  + destruct f ; done.
  + destruct f, f1 ; try done.
    1,2: destruct (v == v0) eqn: Hv ; last by rewrite andFb ; done.
    1,2: move /eqP : Hv => Hv ; rewrite andTb Hv.
    1,2: destruct (f0 =? f2) eqn: Hf ; last by rewrite andFb ; done.
    1,2: apply ftype_eqn_eq in Hf ; rewrite andTb Hf.
    1,2: intro ; apply IHfx in H.
    1,2: rewrite H //.
Qed.

Lemma ftype_eqn_sym (x y : ftype) : x =? y -> y =? x
with ffield_eqn_sym (fx fy : ffield) : ffield_eqn fx fy -> ffield_eqn fy fx.
Proof.
  - intros H. apply ftype_eqn_eq in H. rewrite H. apply ftype_eqn_refl.
  - intros H. apply ffield_eqn_eq in H. rewrite H. apply ffield_eqn_refl.
Qed.

Lemma ftype_eqn_trans (x y z : ftype) : x =? y -> y =? z -> x =? z
with ffield_eqn_trans (fx fy fz : ffield) : ffield_eqn fx fy -> ffield_eqn fy fz -> ffield_eqn fx fz.
Proof.
  - intros H1 H2.
    apply ftype_eqn_eq in H1.
    apply ftype_eqn_eq in H2.
    rewrite H1 H2.
    apply ftype_eqn_refl.
  - intros H1 H2.
    apply ffield_eqn_eq in H1.
    apply ffield_eqn_eq in H2.
    rewrite H1 H2.
    apply ffield_eqn_refl.
Qed.

Instance ftype_eqn_Reflexive : Reflexive (@ftype_eqn) := @ftype_eqn_refl.
Instance ftype_eqn_Symmetric : Symmetric (@ftype_eqn) := @ftype_eqn_sym.
Instance ftype_eqn_Transitive : Transitive (@ftype_eqn) := @ftype_eqn_trans.
Instance ftype_eqn_Equivalence : Equivalence (@ftype_eqn) :=
  { Equivalence_Reflexive := ftype_eqn_Reflexive;
    Equivalence_Symmetric := ftype_eqn_Symmetric;
    Equivalence_Transitive := ftype_eqn_Transitive }.
Instance ffield_eqn_Reflexive : Reflexive (@ffield_eqn) := @ffield_eqn_refl.
Instance ffield_eqn_Symmetric : Symmetric (@ffield_eqn) := @ffield_eqn_sym.
Instance ffield_eqn_Transitive : Transitive (@ffield_eqn) := @ffield_eqn_trans.
Instance ffield_eqn_Equivalence : Equivalence (@ffield_eqn) :=
  { Equivalence_Reflexive := ffield_eqn_Reflexive;
    Equivalence_Symmetric := ffield_eqn_Symmetric;
    Equivalence_Transitive := ffield_eqn_Transitive }.

Lemma ftype_eqP : forall (x y : ftype), reflect (x = y) (x =? y)
with ffield_eqP : forall (fx fy : ffield), reflect (fx = fy) (ffield_eqn fx fy).
Proof.
  intros.
  generalize (ftype_eq_dec x y) ; intro.
  destruct H.
  * assert (x =? y) by (apply ftype_eqn_eq, e).
    rewrite H ; apply ReflectT, e.
  * assert (~ (x =? y)) by (contradict n ; apply ftype_eqn_eq, n).
    move /negP : H => H ; apply negbTE in H.
    rewrite H ; apply ReflectF, n.

  intros fx fy.
  generalize (ffield_eq_dec fx fy) ; intro.
  destruct H.
  * assert (ffield_eqn fx fy) by (apply ffield_eqn_eq, e).
    rewrite H; apply ReflectT, e.
  * assert (~ ffield_eqn fx fy) by (contradict n ; apply ffield_eqn_eq, n).
    move /negP : H => H ; apply negbTE in H.
    rewrite H ; apply ReflectF, n.
Qed.

Definition ftype_eqMixin := EqMixin ftype_eqP.
Definition ffield_eqMixin := EqMixin ffield_eqP.
Canonical ftype_eqType := Eval hnf in EqType ftype ftype_eqMixin.
Canonical ffield_eqType := Eval hnf in EqType ffield ffield_eqMixin.

End Ftype.

Inductive fcomponent : Set :=
| In_port
| Instanceof
| Memory
| Node
| Out_port
| Register
| Wire
| Fmodule
.


(** eq dec *)
Lemma component_eq_dec : forall {x y : fcomponent}, {x = y} + {x <> y}.
Proof. decide equality. Qed.
Definition component_eqn (x y : fcomponent) : bool :=
match x, y with In_port, In_port | Instanceof, Instanceof | Memory, Memory | Node, Node
| Out_port, Out_port | Register, Register | Wire, Wire | Fmodule, Fmodule => true
| _, _ => false end.
Lemma component_eqP : Equality.axiom component_eqn.
Proof. unfold Equality.axiom, component_eqn. intros.
destruct x, y ; try (apply ReflectF ; discriminate).
all : (apply ReflectT ; reflexivity).
Qed.
Canonical component_eqMixin := EqMixin component_eqP.
Canonical component_eqType := Eval hnf in EqType fcomponent component_eqMixin.




