----------------- MODULE TR -----------------------
EXTENDS Naturals, FiniteSets
relationsFrom(c, R) == { <<r1, r2>> \in R : r1 = c }
neighboursFromOne(c, R) == { r[2] : r \in relationsFrom(c, R) }
neighbours(C, A) == UNION{neighboursFromOne(c, A) : c \in C}
isSafe(C, A) == \A c \in C : c \notin A

(* tlaplus/blob/master/examples/TransitiveClosure/TransitiveClosure.tla    *)

(* Mathematicians say that R is a relation on a set S iff R is a subset of *)
(* S \X S.  Let the `support' of a relation R be the set of all elements s  *)
(* such that `s R t' or `t R s' for some t.  Then any relation is a        *)
(* relation on its support.  Moreover, the support of R is the support of  *)
(* TC(R).  So, to define the transitive closure of R, there's no need to   *)
(* say what set R is a relation on.                                        *)

Support(R) == { r[1] : r \in R } \cup { r[2] : r \in R }

(***************************************************************************)
(* The following definition is TC4(R) in examples TransitiveClosure.tla    *)
(* The following definition is (asymptotically) the most efficient.  It is *)
(* essentially the TLA+ representation of Warshall's algorithm.            *)
(* (Warshall's algorithm is typically written as an iterative procedure    *)
(* for the case of a relation on a set i..j of integers, when the relation *)
(* is represented as a Boolean-valued function.)                           *)
(***************************************************************************)
TC(R) ==
  LET S == Support(R)
      RECURSIVE TCR(_)
      TCR(T) == IF T = {} 
                  THEN R
                  ELSE LET r == CHOOSE s \in T : TRUE
                           RR == TCR(T \ {r})
                       IN  RR \cup {<<s, t>> \in S \X S : 
                                      <<s, r>> \in RR /\ <<r, t>> \in RR}
  IN  TCR(S)

Reachable(R, I) == I \cup neighbours(I, TC(R))


(***************************************************************************)
(* A function is injective iff it maps each element in its domain to a     *)
(* distinct element.                                                       *)
(*                                                                         *)
(* This definition is overridden by TLC in the Java class SequencesExt.    *)
(* The operator is overridden by the Java method with the same name.       *)
(***************************************************************************)
IsInjective(f) == \A a,b \in DOMAIN f : f[a] = f[b] => a = b

SetToSeq(TheSet) == 
  (**************************************************************************)
  (* Convert a set to some sequence that contains all the elements of the   *)
  (* set exactly once, and contains no other elements.                      *)
  (**************************************************************************)
  CHOOSE f \in [1..Cardinality(TheSet) -> TheSet] : IsInjective(f)

====================================================