From mathcomp Require Import ssreflect ssrfun eqtype ssrnat seq.

Definition nat_eqType := Equality.clone nat _.
Definition unit_eqType := Equality.clone unit _.
Definition prod_eqType (T1 T2 : eqType) := Equality.clone (T1 * T2)%type _.
Definition seq_eqType (T : eqType) := Equality.clone (seq T) _.

Definition EqMixin {T : Type} {e : T -> T -> bool} (eqP : Equality.axiom e) :=
  Equality.Mixin eqP.

Definition EqType (T : Type) (mixin : Equality.mixin_of T) : eqType :=
  Equality.Pack (Equality.Class mixin).
