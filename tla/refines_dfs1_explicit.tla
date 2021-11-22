---- MODULE refines_dfs1_explicit ----
EXTENDS safety_dfs1

ExhaustiveSafety == INSTANCE safety_exhaustive_explicit
    WITH
        I <- I, \*Cardinality(K) <= 1,
        K <- K1,
        CheckNeighbours <- FALSE

ExhaustiveSafety_abs == ExhaustiveSafety!FairSpec
THEOREM FairSpec => ExhaustiveSafety!FairSpec

==========================================