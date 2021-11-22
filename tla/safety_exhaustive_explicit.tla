---- MODULE safety_exhaustive_explicit ----
EXTENDS TR, FiniteSets, simple_nfa, TLC

CONSTANTS 
      Initial               \* a set of initial elements
    , R                     \* an arbitrary homogeneous relation 
    , Accepting             \* a set of unsafe elements

VARIABLES 
      K                     \* the Known set
    , F                     \* the Frontier set
    , I                     \* is not initialized ?
    , S                     \* is safe
    , CheckNeighbours       \* if true we check neighbours if false we check the frontier
Init == K = {}
     /\ F = {}
     /\ I = TRUE                                         \* true during initialization only
     /\ S = TRUE
     /\ CheckNeighbours \in {TRUE, FALSE}
vars == <<K, F, I, S, CheckNeighbours>>

TheUnsafeEnd == ~S /\ UNCHANGED vars
TheSafeEnd == ~I /\ F = {} /\ UNCHANGED vars

Step == 
    S 
    /\ \E A \in SUBSET F:                                   \* get an *A*ttack surface from the Frontier
        (I \/ Cardinality(A) = 1)
        /\ LET 
            N == IF I THEN Initial ELSE neighbours(A, R) \* during initialization get the initial states, get the *N*eightbours from the *A*ttack surface
        IN
              K' = K \union N
            /\ F' = (F \ A) \union (N \ K)
            /\ I' = FALSE                                \* Any step deasserts the initialization phase
            /\ (IF (S /\ ((IF CheckNeighbours THEN N ELSE A) \intersect Accepting # {})) THEN S' = ~S ELSE UNCHANGED S)
            /\ UNCHANGED CheckNeighbours
Next == Step \/ TheSafeEnd \/ TheUnsafeEnd
Spec == Init /\ [][Next]_vars
FairSpec == Spec /\ WF_vars(Next)

unsafePred          == S = FALSE
exhaustivePred      == K = Reachable(R, Initial)

exhaustiveOrUnsafe  == (<>[]exhaustivePred) \/ (<>[] unsafePred)
endReached == (<>[] ENABLED(TheSafeEnd)) \/ (<>[] ENABLED (TheUnsafeEnd))
safeEndImpliesExhaustive == [] (ENABLED(TheSafeEnd) => exhaustivePred)
notExhaustiveImpliesUnsafeEnd == ([]~exhaustivePred) => <>[] ENABLED (TheUnsafeEnd)

(* The following invariant is too strong *)
\* whenInKnownUnsafeDetected == [] ((Accepting \intersect K # {}) => ( ~S))

whenInKnownFatalyDetected == [] ((Accepting \intersect K # {}) => (<>[] ~S))

ASSUME /\ Print (Reachable(R, Initial), TRUE)


==============================
