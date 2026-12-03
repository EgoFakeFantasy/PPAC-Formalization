# PPAC migration instructions

Use the pinned YesMetaZFC pure-set signature, native ZF theory and original FirstOrder.Derives kernel. Preserve the internal consistency formulas, the two theorem types in Check.lean and the original proof checker. Keep arbitrary schema parameters, all internal proof codes, binder order and all-set quantifiers exact.

Reuse the OpenAI symmetric forcing construction, the existing YesMetaZFC L interpretation and companion proofs. Preserve the source-to-native derivation transport and the proved equivalences of the Separation/Collection and choice presentations. Use the same constructed model to interpret proof roots. Do not add choice or inaccessible premises to the background theory, or restore retired reflection and packet implementations.

See README.md and docs/AGENT_WORKFLOW.zh-CN.md for the original 1–11 stages. Run one Lean compiler at a time. After targeted changes, verify the two proof certificates using scripts/verify.py. Keep provenance, licenses and the pinned trust baseline. Publishing local work requires the user's current authorization.
