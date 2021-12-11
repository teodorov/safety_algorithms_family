---- MODULE safety_bfs ----
EXTENDS TR, Sequences, Naturals, FiniteSets, simple_nfa, TLC

CONSTANTS 
      Initial               \* a set of initial elements
    , R                     \* an arbitrary homogeneous relation 
    , Accepting             \* a set of unsafe elements

VARIABLES 
      K                     \* the Known set
    , F                     \* the Frontier set
    , I                     \* is not initialized ?
    , S                     \* is safe
Init == K = {}
     /\ F = <<>>
     /\ I = TRUE                                         \* true during initialization only
     /\ S = TRUE
vars == <<K, F, I, S>>

\* ASSUME Cardinality(Initial) = 2

(***************************************************************************)
(* A function is injective iff it maps each element in its domain to a     *)
(* distinct element.                                                       *)
(*                                                                         *)
(* This definition is overridden by TLC in the Java class SequencesExt.    *)
(* The operator is overridden by the Java method with the same name.       *)
(***************************************************************************)
IsInjective(f) == \A a,b \in DOMAIN f : f[a] = f[b] => a = b

SetToSeq(TheSet) == 
  (**************************************************************************)
  (* Convert a set to some sequence that contains all the elements of the   *)
  (* set exactly once, and contains no other elements.                      *)
  (**************************************************************************)
  CHOOSE f \in [1..Cardinality(TheSet) -> TheSet] : IsInjective(f)

TheUnsafeEnd == ~S /\ UNCHANGED vars
TheSafeEnd == ~I /\ Len(F) = 0 /\ UNCHANGED vars

Step == 
    S /\ (I \/ Len(F) # 0)
    /\ 
    LET 
        N == IF I /\ Len (F) = 0 THEN Initial ELSE neighbours ({ Head(F) }, R)
    IN
          K' = K \cup N
        /\ (F' = IF Len(F) = 0 THEN SetToSeq(N \ K) ELSE Tail(F) \circ SetToSeq(N \ K))
        /\ I' = FALSE                                \* Any step deasserts the initialization phase
        /\ (IF (S /\ \E c \in N : c \in Accepting) THEN S' = ~S ELSE UNCHANGED S)
    
Next == Step \/ TheSafeEnd \/ TheUnsafeEnd
Spec == Init /\ [][Next]_vars
FairSpec == Spec /\ WF_vars(Next)

unsafePred          == S = FALSE
exhaustivePred      == K = Reachable(R, Initial)

exhaustiveOrUnsafe  == (<>[]exhaustivePred) \/ (<>[] unsafePred)
endReached == (<>[] ENABLED(TheSafeEnd)) \/ (<>[] ENABLED (TheUnsafeEnd))
safeEndImpliesExhaustive == [] (ENABLED(TheSafeEnd) => exhaustivePred)
notExhaustiveImpliesUnsafeEnd == ([]~exhaustivePred) => <>[] ENABLED (TheUnsafeEnd)

whenInKnownUnsafeDetected == [] ((Accepting \intersect K # {}) => ( ~S))
whenInKnownFatalyDetected == [] ((Accepting \intersect K # {}) => (<>[] ~S))

ASSUME /\ Print (Reachable(R, Initial), TRUE)


==============================
