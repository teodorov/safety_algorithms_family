---- MODULE refines_dfs1_exhaustive ----
EXTENDS safety_dfs1

ExhaustiveSafety == INSTANCE safety_exhaustive
    WITH
        K <- K1,
        CheckNeighbours <- FALSE

ExhaustiveSafety_abs == ExhaustiveSafety!FairSpec
THEOREM FairSpec => ExhaustiveSafety!FairSpec

==========================================