# Lean formalization of Note 2019

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Bodies, Fiber, Projection, SupportEstimate, Nearest, Completion, Plane, Cover, Chains, Arc, NonOpen, Support, JetRules, JetSupport, Patch, Frame, ArcFromJet, ChartBound, HomLift, Perspective, LiftBound, Analytic, Eigen, Original, Homogeneous, SupportConvex, SupportBody, Bump, Taylor, Final, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

Earlier related Lean ingredients include the Tau Ceti library's [support-function attainment](https://github.com/TauCetiProject/TauCeti/blob/6c82dc346a050aea55607fb0893b6f43e66bc70a/TauCeti/Analysis/Convex/SupportFunction.lean#L374) (4 December 2026) and [width–difference-body support identity](https://github.com/TauCetiProject/TauCeti/blob/b704d89c385cea4afe743ccdd4e5dfa6dd391fbb/TauCeti/Analysis/Convex/Width.lean#L153) (6 December 2026). They are formalized ingredients, not proofs of Question 2 and not imported assumptions in this formalization. The related BodiesOfConstantWidth roadmap has proposed targets, not a finished completion theorem in the version inspected. No earlier formalization of this exact question was found by targeted searches.
