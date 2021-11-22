---- MODULE safety ----
EXTENDS TR, FiniteSets, Naturals, simple_nfa, TLC

CONSTANTS 
      Initial               \* a set of initial elements
    , R                     \* an arbitrary homogeneous relation 
    , Accepting             \* a set of unsafe elements

VARIABLES 
      K
    , F
    , I
    , S 
    , CheckNeighbours       \* if true we check neighbours if false we check the frontier
    , HashFn
    , RK
AllStates == Initial \cup Support(R) \cup Accepting
Init == 
      K = {}
    /\ F = {}
    /\ I = TRUE                                \* true during initialization only
    /\ S = TRUE
    /\ CheckNeighbours \in {TRUE, FALSE}
    /\ HashFn \in [AllStates -> AllStates]
    \*  History variables for property verification
    /\ RK = {}                                  \* The states *R*eally *K*nown

vars == <<K, F, I, S, CheckNeighbours, HashFn, RK>>

TheUnsafeEnd == ~S /\ UNCHANGED vars
TheSafeEnd == ~I /\ F = {} /\ UNCHANGED vars

Step ==  
    S 
    /\  \E A \in SUBSET F:
        (I \/ A /= {})
        /\ LET 
            N == IF I THEN Initial ELSE neighbours(A, R) \* if during initialization then get the initial states
        IN
            /\ K' = K \union { x \in AllStates : \E y \in N : HashFn[x] = HashFn[y]}
            /\ F' \in SUBSET ( (F \ A) \union (N \ K) )
            /\ I' = FALSE                       \* Any step deasserts the initialization phase
            /\ (IF (S /\ ((IF CheckNeighbours THEN N ELSE A) \intersect Accepting # {})) THEN S' = ~S ELSE UNCHANGED S)
            /\ UNCHANGED <<CheckNeighbours, HashFn>>
            \* update the history variables needed for property verification
            /\ RK' = RK \cup N
Next == Step \/ TheSafeEnd \/ TheUnsafeEnd
Spec == Init /\ [][Next]_vars 
FairSpec == Spec /\ WF_vars(Next)

endReached == (<>[] ENABLED(TheSafeEnd)) \/ (<>[] ENABLED (TheUnsafeEnd))
whenInKnownUnsafeDetected == [] ((Accepting \intersect RK # {}) => ( ~S))
whenInKnownFatalyDetected == [] ((Accepting \intersect RK # {}) => (<>[] ~S))
CheckNeighboursImpWhenInKnownFatalyDetected == [] ( CheckNeighbours => ( ((Accepting \intersect RK) # {}) => (<>[] ~S) ) )

ASSUME /\ Print (Reachable(R, Initial), TRUE)
       /\ Print (AllStates, TRUE)

identityFn == CHOOSE f \in [AllStates -> AllStates] : \A x \in AllStates : f[x] = x

keqrk == [] ( HashFn = identityFn => [] (K = RK) )

identity == HashFn = identityFn
ASSUME 
    /\ Print ( identityFn [ 2 ] = identityFn[1], TRUE)
    /\ Print ( { x \in AllStates : \E y \in {1, 2} : identityFn[ x ] = identityFn [ y ] }, TRUE)
==============================
