---- MODULE refines_dfs1_exhaustive ----
EXTENDS safety_dfs1

ExhaustiveSafety == INSTANCE safety_exhaustive
    WITH
        I <- I, \*Cardinality(K) <= 1,
        K <- K1

ExhaustiveSafety_abs == ExhaustiveSafety!FairSpec
THEOREM FairSpec => ExhaustiveSafety!FairSpec

==========================================