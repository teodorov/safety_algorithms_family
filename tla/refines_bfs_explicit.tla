---- MODULE refines_bfs_explicit ----
EXTENDS safety_bfs

ToSet(s) ==
  (*************************************************************************)
  (* The image of the given sequence s. Cardinality(ToSet(s)) <= Len(s)    *)
  (* see https://en.wikipedia.org/wiki/Image_(mathematics)                 *)
  (*************************************************************************)
  { s[i] : i \in DOMAIN s }

ExhaustiveSafety == INSTANCE safety_exhaustive_explicit
    WITH
        F <- ToSet(F),
        CheckNeighbours <- TRUE

ExhaustiveSafety_abs == ExhaustiveSafety!FairSpec
THEOREM FairSpec => ExhaustiveSafety!FairSpec

==========================================