(* SPDX-License-Identifier: LGPL-2.1-or-later *)
(* Heavy usage of relational natural numbers (OCanren.Std.Nat) and addition *)

open Printf
open OCanren        (* core relational machinery: goal, conde, Fresh, run, ... *)
open OCanren.Std    (* Bool, List, Nat, ...                          *)
open Tester         (* run_r, q, qh, qr, qrh, REPR                  *)

(* ------------------------------------------------------------------ *)
(* Local shorthands                                                   *)
(* ------------------------------------------------------------------ *)

(* [?$n] injects a ground nat [n] into the relational domain          *)
let ( ?$ ) = Nat.nat
(* [nats [1;2;3]] builds an injected list of nats (from Std)          *)
let nats   = OCanren.Std.nat_list

(* Reifiers + printers for the tester                                 *)
let run_nat      n = run_r Nat.prj_exn            (GT.show Nat.ground)  n
let run_nat_pair n = run_r (Pair.prj_exn Nat.prj_exn)
                       (GT.show Pair.ground @@ GT.show Nat.ground) n
let run_nat_list n = run_r (List.prj_exn Nat.prj_exn)
                       (GT.show List.ground @@ GT.show Nat.ground) n

(* ------------------------------------------------------------------ *)
(* Derived relations built on top of Nat.addo                         *)
(* ------------------------------------------------------------------ *)

(* Relational sum of a list of nats:  foldr addo over the list        *)
let sumo lst acc = List.foldro Nat.addo (?$0) lst acc

(* Relational difference: [subo x y z] holds when [z + y == x]        *)
(* (i.e. z = x - y, defined entirely through addition!)               *)
let subo x y z = Nat.addo z y x

(* Relational Fibonacci via repeated additions                        *)
(* [fibo n a b f] — with the invariant [a = fib(i), b = fib(i+1)],    *)
(* walks [n] steps using [addo] and unifies [f] with the result       *)
let rec fibo n a b f =
  conde [
    (* base: n == 0, a is the answer                                  *)
    (n === Nat.zero) &&& (f === a);
    (* step: fib (S n') with (b, a+b)                                 *)
    Fresh.four (fun n' a' b' f' ->
      (n === Nat.succ n') &&&
      (a' === b) &&&
      (Nat.addo a b b') &&&
      (fibo n' a' b' f')
    )
  ]

(* ------------------------------------------------------------------ *)
(* Examples                                                           *)
(* ------------------------------------------------------------------ *)

let () =
  print_endline "== Forward: 2 + 3 ==";
  run_nat 1 q qh (REPR (fun q     -> Nat.addo ?$2 ?$3 q                    ));

  print_endline "== Backward: q + 1 == 3 ==";
  run_nat 1 q qh (REPR (fun q     -> Nat.addo q    ?$1 ?$3                 ));

  print_endline "== Doubly-backward (infinite): q + r == 2, first 5 answers ==";
  run_nat_pair 5 qr qrh (REPR (fun q r -> Nat.addo q r ?$2                 ));

  print_endline "== Associativity witness: (1+2)+4 == 1+(2+4), first answer ==";
  run_nat 1 q qh (REPR (fun q     -> fresh (a b) (
                            Nat.addo ?$1 ?$2 a &&&
                            Nat.addo a   ?$4 q &&&
                            Nat.addo ?$2 ?$4 b &&&
                            Nat.addo ?$1   b q )));

  print_endline "== Sum of a list [1;2;3;4] ==";
  run_nat 1 q qh (REPR (fun q     -> sumo (nats [1;2;3;4]) q               ));

  print_endline "== Which list of 3 nats sums to 2? (first 3 answers) ==";
  run_nat_list 3 q qh (REPR (fun q     -> fresh (a b c) (
                            q === a % (b % (c % nil)) &&&
                            sumo q ?$2 )));

  print_endline "== mapo (q + 1) over [0;1;2] must give [1;2;3]: solve q ==";
  run_nat 1 q qh (REPR (fun q     -> List.mapo (Nat.addo q) (nats [0;1;2]) (nats [1;2;3])));

  print_endline "== Subtraction expressed via addition: 5 - 2 ==";
  run_nat 1 q qh (REPR (fun q     -> subo ?$5 ?$2 q                        ));

  print_endline "== Fibonacci: fib(5) ==";
  run_nat 1 q qh (REPR (fun q     -> fibo ?$5 ?$0 ?$1 q                    ));

  print_endline "== Triangular numbers: sum of [1..4] ==";
  run_nat 1 q qh (REPR (fun q     -> sumo (nats [1;2;3;4]) q               ))
