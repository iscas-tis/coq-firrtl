From mathcomp Require Import ssreflect ssrfun eqtype ssrnat seq.

Definition nat_eqType := [eqType of nat].
Definition unit_eqType := [eqType of unit].
Definition prod_eqType (T1 T2 : eqType) := [eqType of (T1 * T2)%type].
Definition seq_eqType (T : eqType) := [eqType of seq T].

Definition EqMixin {T : Type} {e : T -> T -> bool} (eqP : Equality.axiom e) :=
  Equality.Mixin eqP.

Definition EqType (T : Type) (mixin : Equality.mixin_of T) : eqType :=
  Equality.Pack (Equality.Class mixin).
