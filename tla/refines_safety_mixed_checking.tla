---- MODULE refines_safety_mixed_checking ----
EXTENDS safety

Safety == INSTANCE safety_mixed_checking
        

Safety_abs == Safety!FairSpec
THEOREM FairSpec => Safety!FairSpec

==========================================