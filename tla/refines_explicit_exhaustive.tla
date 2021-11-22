---- MODULE refines_explicit_exhaustive ----
EXTENDS safety_exhaustive_explicit

AllStates == Initial \cup Support(R) \cup Accepting

ExhaustiveSafety == INSTANCE safety_exhaustive

ExhaustiveSafety_abs == ExhaustiveSafety!FairSpec
THEOREM FairSpec => ExhaustiveSafety!FairSpec

==========================================