Require Import Arith Lia.
Require Import List.
Import ListNotations.
Require Import Recdef.
Require Import Sorted.
Require Import Permutation.

Function bubble (l: list nat) {measure length l} :=
  match l with
  | nil => nil
  | x::nil => x::nil
  | x::(y::l') =>
      if x <=? y
      then x::(bubble (y::l'))
      else y::(bubble (x::l'))
  end.
Proof.
  - auto.
  - auto.
Defined.

Fixpoint bs (l: list nat) :=
  match l with
  | nil => nil
  | h::l' => bubble (h::(bs l'))
  end.

Lemma bubble_insert: forall l x y, 
  x <= y -> x :: bubble (y::l) = bubble (x::y::l).
Proof.
  intros. apply eq_sym. rewrite bubble_equation. 
  destruct (x <=? y) eqn:H'.
  - reflexivity.
  - apply Nat.leb_gt in H'. lia.
Qed.

Lemma bubble_comm: forall h2 x l', 
  bubble (h2 :: x :: l') = bubble (x :: h2 :: l').
Proof.
  intros. rewrite bubble_equation. destruct (h2 <=? x) eqn:H.
  - apply eq_sym. rewrite bubble_equation. destruct (x <=? h2) eqn:H'.
    + apply Nat.leb_le in H. apply Nat.leb_le in H'. 
      apply Nat.le_antisymm in H; try assumption.
      subst h2. reflexivity.
    + reflexivity.
  - rewrite bubble_insert.
    + reflexivity.
    + apply Nat.leb_gt in H. apply Nat.lt_le_incl. assumption.
Qed.

Lemma bubble_perm: forall l a, Permutation (a :: l) (bubble (a :: l)).
Proof.
  induction l as [| b l' IHl].
  - intros. apply Permutation_refl.
  - intros. rewrite bubble_equation. destruct (a <=? b) eqn:Hab.
    + apply Permutation_cons. reflexivity. apply (IHl b).
    + apply Permutation_trans with (b :: a :: l').
      * apply perm_swap.
      * apply Permutation_cons. reflexivity. apply (IHl a).
Qed.

Lemma bubble_sorted: forall l' x, Sorted le l' -> Sorted le (bubble (x::l')).
Proof.
  intros l'. induction l' as [| h l' IH].
  - intros x H. rewrite bubble_equation. constructor; constructor.
  - intros x H. rewrite bubble_equation. destruct (x <=? h) eqn:Hxh.
    + destruct l' as [| h2 l''].
      * rewrite bubble_equation. apply Sorted_cons.
        ** apply Sorted_cons; constructor.
        ** constructor. apply Nat.leb_le. assumption.
      * rewrite bubble_equation. destruct (h <=? h2) eqn:Hhh2.
        ** apply Sorted_cons.
           *** rewrite bubble_insert.
               **** apply IH. inversion H. assumption.
               **** apply Nat.leb_le. assumption.
           *** constructor. apply Nat.leb_le. assumption.
        ** inversion H as [| ? ? Hsorted Hrel]. subst.
           inversion Hrel as [| ? ? Hhh2']. subst.
           apply Nat.leb_gt in Hhh2. lia.
    + destruct l' as [| h2 l''].
      * rewrite bubble_equation. apply Sorted_cons.
        ** apply Sorted_cons; constructor.
        ** constructor. apply Nat.leb_gt in Hxh. lia.
      * rewrite bubble_equation. destruct (x <=? h2) eqn:Hxh2.
        ** apply Sorted_cons.
           *** rewrite bubble_insert.
               **** apply IH. inversion H. assumption.
               **** apply Nat.leb_le. assumption.
           *** constructor. apply Nat.leb_gt in Hxh. lia.
        ** inversion H as [| ? ? Hsorted Hrel]. subst.
           inversion Hrel as [| ? ? Hhh2]. subst.
           apply Sorted_cons.
           *** rewrite bubble_insert.
               **** rewrite bubble_comm. apply IH. assumption.
               **** apply Nat.leb_gt in Hxh2. lia.
           *** constructor. assumption.
Qed.

Lemma bs_sorted: forall l, Sorted le (bs l).
Proof.
  induction l.
  - simpl. apply Sorted_nil.
  - simpl. apply bubble_sorted. apply IHl.
Qed.

Lemma bs_perm: forall l, Permutation (bs l) l.
Proof.
  induction l as [| a t IH].
  - apply Permutation_refl.
  - simpl. apply Permutation_sym. apply Permutation_trans with (a :: bs t).
    + apply perm_skip. apply Permutation_sym. apply IH.
    + apply bubble_perm.
Qed.

Theorem bubble_sort_correct: forall l, 
  Sorted le (bs l) /\ Permutation (bs l) l.
Proof.
  intro l. split.
  - apply bs_sorted.
  - apply bs_perm.
Qed.