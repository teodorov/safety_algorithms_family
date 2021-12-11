---- MODULE reach_bfs ----
EXTENDS TR, Sequences, Naturals, FiniteSets, simple_nfa, TLC

CONSTANTS 
      Initial               \* a set of initial elements
    , R                     \* an arbitrary homogeneous relation 

VARIABLES 
      K                     \* the Known set
    , F                     \* the Frontier set
    , I                     \* did we touch the graph, initialization phase
Init == K = {}
     /\ F = <<>>
     /\ I = TRUE                                         \* true during initialization only
vars == <<K, F, I>>

TheEnd == ~I /\ Len(F) = 0 /\ UNCHANGED vars

Step == 
    (I \/ Len(F) # 0)
    /\ 
    LET 
        N == IF I /\ Len (F) = 0 THEN Initial ELSE neighbours ({ Head(F) }, R)
    IN
          K' = K \cup N
        /\ (F' = IF Len(F) = 0 THEN SetToSeq(N \ K) ELSE Tail(F) \circ SetToSeq(N \ K))
        /\ I' = FALSE                                \* Any step deasserts the initialization phase
    
Next == Step \/ TheEnd
Spec == Init /\ [][Next]_vars
FairSpec == Spec /\ WF_vars(Next)

exhaustivePred      == K = Reachable(R, Initial)

exhaustive  == <>[]exhaustivePred
endReached == (<>[] ENABLED(TheEnd))
endReached1 == <>[]  ( ~I /\ Len(F) = 0 )
endImpliesExhaustive == [] (( ~I /\ Len(F) = 0 ) => exhaustivePred)

ASSUME /\ Print (Reachable(R, Initial), TRUE)


==============================
