---- MODULE refines_exhaustive_safety ----
EXTENDS safety_exhaustive

AllStates == Initial \cup Support(R) \cup Accepting
Safety == INSTANCE safety
    WITH
        HashFn <- CHOOSE f \in [AllStates -> AllStates] : \A x \in AllStates : f[x] = x,
        RK <- K

Safety_abs == Safety!FairSpec
THEOREM FairSpec => Safety!FairSpec

==========================================