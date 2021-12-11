---- MODULE reach_exhaustive ----
EXTENDS TR, simple_nfa, TLC, FiniteSets, Naturals

CONSTANTS 
      Initial               \* a set of initial elements
    , R                     \* an arbitrary homogeneous relation 

VARIABLES 
      K                     \* the Known set
    , F                     \* the Frontier set
    , I                     \* is not initialized ?

Init == K = {}
     /\ F = {}
     /\ I = TRUE                                         \* true during initialization only
    
vars == <<K, F, I>>

TheEnd == ~I /\ F = {} /\ UNCHANGED vars

Step == 
    \E A \in SUBSET F:                                   \* get an *A*ttack surface from the Frontier
        (I \/ A /= {})
        /\ LET 
            N == IF I THEN Initial ELSE neighbours(A, R) \* during initialization get the initial states, get the *N*eightbours from the *A*ttack surface
        IN
              K' = K \union N
            /\ F' = (F \ A) \union (N \ K)
            /\ I' = FALSE                                \* Any step deasserts the initialization phase
            
Next == Step \/ TheEnd
Spec == Init /\ [][Next]_vars
FairSpec == Spec /\ WF_vars(Next)

exhaustivePred      == K = Reachable(R, Initial)

exhaustive  == <>[]exhaustivePred
endReached == (<>[] ENABLED(TheEnd))
endReached1 == <>[]  ( ~I /\ F = {} )
endImpliesExhaustive == [] (( ~I /\ F = {} ) => exhaustivePred)

ASSUME /\ Print (Reachable(R, Initial), TRUE)

==============================
