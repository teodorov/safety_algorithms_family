---- MODULE refines_symbolic_exhaustive ----
EXTENDS safety_symbolic

AllStates == Initial \cup Support(R) \cup Accepting

ExhaustiveSafety == INSTANCE safety_exhaustive
    WITH 
        CheckNeighbours <- TRUE

ExhaustiveSafety_abs == ExhaustiveSafety!FairSpec
THEOREM FairSpec => ExhaustiveSafety!FairSpec

==========================================