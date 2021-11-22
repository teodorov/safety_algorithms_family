---- MODULE refines_symbolic_exhaustive ----
EXTENDS safety_symbolic

AllStates == Initial \cup Support(R) \cup Accepting

ExhaustiveSafety == INSTANCE safety_exhaustive

ExhaustiveSafety_abs == ExhaustiveSafety!FairSpec
THEOREM FairSpec => ExhaustiveSafety!FairSpec

==========================================