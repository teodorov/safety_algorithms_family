---- MODULE safety_dfs1 ----
EXTENDS TR, Sequences, Naturals, FiniteSets, simple_nfa, TLC

CONSTANTS 
      Initial               \* a set of initial elements
    , R                     \* an arbitrary homogeneous relation 
    , Accepting             \* a set of unsafe elements

VARIABLES 
      K                     \* the Known set
    , Stack                 \* the Stack
    , I                     \* is not initialized ?
    , S                     \* is safe
    , F                     \* *F*rontier needed for the raffinement mapping
    , K1                    \* Known needed for the raffinement mapping
Init == K = {}
     /\ Stack = <<>> 
     /\ I = TRUE                                         \* true during initialization only
     /\ S = TRUE 
     /\ F = {}
     /\ K1 = {}
vars == <<K, Stack, I, S, F, K1>>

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
TheSafeEnd == ~I /\ Len(Stack) = 0 /\ UNCHANGED vars

sf_hasNext(frame) == frame.index <= Len(frame.neighbours)

Step == 
    S /\ (I \/ Len(Stack) # 0)
    /\ 
    IF I THEN
        /\ Stack' = << [ configuration |-> {}, neighbours |-> SetToSeq(Initial), index |-> 1] >>
        /\ I' = FALSE
        /\ F' = F \cup Initial
        /\ K1' = K1 \cup Initial
        /\ UNCHANGED <<K, S>>
    ELSE
        /\ I' = FALSE
        /\ LET frame == Head(Stack) IN
            /\   IF sf_hasNext(frame) THEN
                    LET target == frame.neighbours[ frame.index ] IN
                        IF target \in K THEN
                            /\ Stack' = << [ frame EXCEPT !.index = frame.index+1 ] >> \circ Tail(Stack)
                            \* /\ Stack' = << [ configuration |-> frame.configuration, neighbours |-> frame.neighbours, index |-> frame.index+1 ] >> \circ Tail(Stack)
                            /\ F' = (F \ { target })
                            /\ UNCHANGED << K, S, I, K1 >>
                        ELSE 
                            /\ Stack' = << [ configuration |-> { target }, neighbours |-> SetToSeq (neighbours( { target }, R)), index |-> 1 ], [ frame EXCEPT !.index = frame.index+1 ] >> \circ Tail(Stack)
                            \* /\ Stack' = << [ configuration |-> { target }, neighbours |-> SetToSeq (neighbours( { target }, R)), index |-> 1 ], [ configuration |-> frame.configuration, neighbours |-> frame.neighbours, index |-> frame.index+1 ] >> \circ Tail(Stack)
                            /\ K' = K \cup { target }
                            /\ (IF (S /\ (target \in Accepting)) THEN S' = ~S ELSE UNCHANGED S)
                            \* /\ F' = (F \ frame.configuration) \union { target }
                            /\ F' = (F \ { target }) \cup (neighbours( { target }, R) \ K)
                            /\ K1' = K1 \cup (neighbours( { target }, R) \ K)
                            /\ I' = FALSE 
                ELSE 
                    /\ Stack' = Tail(Stack) 
                    /\ UNCHANGED <<K, S, I, F, K1>>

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
