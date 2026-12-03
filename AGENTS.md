# PPAC migration instructions
Use the original YesMetaZFC pure-set signature and FirstOrder.Derives; no new proof kernel.
Read docs/FEASIBILITY.zh-CN.md and docs/AGENT_WORKFLOW.zh-CN.md before continuing.
User correction: read docs/REUSE_CONTRACTS.zh-CN.md first. Reuse the pinned YesMetaZFC interfaces and completed companion-project closing methods before adding any foundation, syntax checker, satisfaction recursion, support-elimination or completeness implementation. An object-level requirement does not justify duplicating existing definitions and proofs.
Follow the remaining execution order in docs/AGENT_WORKFLOW.zh-CN.md and the scope exclusions in docs/SCOPE_REASSESSMENT.zh-CN.md. Start from the two actual Separation arguments in ForcingSourceDensity.lean. Keep the NatPacket/reader route frozen and add supporting code only for a specific missing object derivation consumed by the active call.
Final goal is an object derivation in native ZF: Derives B [] (Con_ZF → Con_target). Read docs/OBJECT_TARGET.zh-CN.md. External consistency transfer is intermediate only; neither it nor ExternalConsistencyGoal is the final deliverable.
Step 1 truth preservation is an intermediate language result and must not be presented as the main theorem.
Keep SourceStatements graph definitions, arbitrary schema parameters, binder order and all-set quantifiers exact.
Source Replacement/native Collection and the two AC presentations require actual derivation equivalences.
Do not import host auxiliary PP as the object sentence. Do not add Choice or inaccessible premises to the ordinary route.
Only one Lean/Lake build at a time; LEAN_NUM_THREADS=1. Run python scripts/verify.py after changes.
Do not restore retired reflection implementations. Do not publish local probes, archives or logs automatically.

Use the original stages 1-11 in AGENT_WORKFLOW, never the later four-row summary or historical S3/STEP4 batch numbering. CheckStep4.lean is NOT the original OpenAI Comparator baseline. Every new proof must identify its pinned source dependency and actual consumer; do not report an existing donor theorem as missing merely because its native adapter is incomplete.
