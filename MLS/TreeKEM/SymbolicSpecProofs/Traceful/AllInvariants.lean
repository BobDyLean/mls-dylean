module

public import MLS.TreeKEM.SymbolicSpec.Traceful.ExecTrace
public import MLS.TreeSync.SymbolicProofs.API
public import MLS.TreeSync.SymbolicProofs.Event.LeafNodeHasBeenVerified
public import MLS.Bootstrap.SymbolicProofs.State.InitKey
public import MLS.Bootstrap.SymbolicProofs.State.KeyPackageStore
public import MLS.Bootstrap.SymbolicProofs.KeyPackage
public import MLS.Bootstrap.SymbolicProofs.GroupInfo
public import MLS.Bootstrap.SymbolicProofs.Welcome
public import MLS.TreeKEM.SymbolicProofs.State.API
public import MLS.TreeKEM.SymbolicProofs.State.NodeKey
public import MLS.TreeKEM.SymbolicProofs.State.EpochSecrets
public import MLS.TreeKEM.SymbolicProofs.State.OnePSKStore
public import MLS.TreeKEM.SymbolicProofs.State.PSKStore
public import MLS.TreeKEM.SymbolicProofs.State.ProposalCache
public import MLS.TreeKEM.SymbolicProofs.State.UpdateCache
public import MLS.TreeKEM.SymbolicProofs.Tree.Labels
public import MLS.TreeKEM.SymbolicProofs.Tree.Operations
public import MLS.TreeKEM.SymbolicProofs.EpochEvent
public import MLS.TreeKEM.SymbolicProofs.KeySchedule
public import MLS.TreeKEM.SymbolicProofs.PSK

/-!
Port of `MLS.TreeKEM.Symbolic.Traceful.AllInvariants`: the invariants assumed by the proofs of the traceful functions
of TreeKEM (`MLS.TreeKEM.SymbolicSpecProofs.Traceful.*`).

Port-specific differences:
- MLS*'s `has_treesync_and_treekem_invariants` is not a class: it conjoins invariants already bundled elsewhere,
  so the proofs assume these bundles:
  `[HasTreesyncInvariants TreeKEM.tkt]` (`has_treesync_invariants tkt`),
  `[HasKeyPackageInvariant]`, `[HasTreesyncTreekemLinkInvariants]`, `[HasIAmInGroupInvariant]`,
  `[HasBootstrapCryptoInvariants]` (which contains `has_mls_keyschedule_invariants`),
  `[HasMlsTreekemInvariants]`, `[HasMlsPskInvariants]`, `[SignWithLabelPred.Has groupInfoSignPred]`
  (`has_group_info_tbs_invariant`), and `[HasTreeKEMProofTrace]` below.
- The state invariants (`has_bootstrap_init_key_state_invariant`, …, `has_psk_store_invariant`) are DyLean state
  invariants (instances): what the proofs need are the proof trace entries of the states,
  bundled in `HasTreeKEMProofTrace` (with the one of the network), as the execution ones in `HasTreeKEMExecTrace`.
-/

namespace MLS.TreeKEM

open DY DY.PersistentLocalState
open MLS MLS.TreeSync MLS.Bootstrap
open DySlop.Map (Map)

/--
The proof trace entries of the states used by the traceful functions of TreeKEM (and of the network),
i.e. MLS*'s `has_*_state_invariant` conjuncts of `has_treesync_and_treekem_invariants`
(the entries of the events are in the bundles of their invariants, e.g. `HasIAmInGroupInvariant`).
The fields are scoped instances in the namespace `MLS.TreeKEM`; the top-level protocol provides them
(`instance: HasTreeKEMProofTrace where`).
-/
public
class HasTreeKEMProofTrace [HasSymbolicInvariants] [Trace.Invariant.Def] [HasTreeSyncExecTrace tkt] [HasTreeKEMExecTrace] where
  [proofTrace0: ProofTrace has% Network]
  [traceInv0: Trace.Invariant has% Network]
  [proofTrace1: ProofTrace has% CompromisableState TreeKEMNodeKeysState]
  [traceInv1: Trace.Invariant has% CompromisableState TreeKEMNodeKeysState]
  [proofTrace2: ProofTrace has% CompromisableState TreeKEMEpochSecret]
  [traceInv2: Trace.Invariant has% CompromisableState TreeKEMEpochSecret]
  [proofTrace3: ProofTrace has% CompromisableState BareTreeSyncTreeKEMState]
  [traceInv3: Trace.Invariant has% CompromisableState BareTreeSyncTreeKEMState]
  [proofTrace4: ProofTrace has% CompromisableState OnePskState]
  [traceInv4: Trace.Invariant has% CompromisableState OnePskState]
  [proofTrace5: ProofTrace has% CompromisableState (Map PskStoreKey PskStoreValue)]
  [traceInv5: Trace.Invariant has% CompromisableState (Map PskStoreKey PskStoreValue)]
  [proofTrace6: ProofTrace has% CompromisableState (Map ProposalCacheKey ProposalAndSender)]
  [traceInv6: Trace.Invariant has% CompromisableState (Map ProposalCacheKey ProposalAndSender)]
  [proofTrace7: ProofTrace has% CompromisableState (Map UpdateCacheKey UpdateCacheValue)]
  [traceInv7: Trace.Invariant has% CompromisableState (Map UpdateCacheKey UpdateCacheValue)]
  [proofTrace8: ProofTrace has% CompromisableState BootstrapInitKeyState]
  [traceInv8: Trace.Invariant has% CompromisableState BootstrapInitKeyState]
  [proofTrace9: ProofTrace has% CompromisableState KeyPackageStorePre]
  [traceInv9: Trace.Invariant has% CompromisableState KeyPackageStorePre]

attribute [reducible, scoped instance] HasTreeKEMProofTrace.proofTrace0
attribute [scoped instance] HasTreeKEMProofTrace.traceInv0
attribute [reducible, scoped instance] HasTreeKEMProofTrace.proofTrace1
attribute [scoped instance] HasTreeKEMProofTrace.traceInv1
attribute [reducible, scoped instance] HasTreeKEMProofTrace.proofTrace2
attribute [scoped instance] HasTreeKEMProofTrace.traceInv2
attribute [reducible, scoped instance] HasTreeKEMProofTrace.proofTrace3
attribute [scoped instance] HasTreeKEMProofTrace.traceInv3
attribute [reducible, scoped instance] HasTreeKEMProofTrace.proofTrace4
attribute [scoped instance] HasTreeKEMProofTrace.traceInv4
attribute [reducible, scoped instance] HasTreeKEMProofTrace.proofTrace5
attribute [scoped instance] HasTreeKEMProofTrace.traceInv5
attribute [reducible, scoped instance] HasTreeKEMProofTrace.proofTrace6
attribute [scoped instance] HasTreeKEMProofTrace.traceInv6
attribute [reducible, scoped instance] HasTreeKEMProofTrace.proofTrace7
attribute [scoped instance] HasTreeKEMProofTrace.traceInv7
attribute [reducible, scoped instance] HasTreeKEMProofTrace.proofTrace8
attribute [scoped instance] HasTreeKEMProofTrace.traceInv8
attribute [reducible, scoped instance] HasTreeKEMProofTrace.proofTrace9
attribute [scoped instance] HasTreeKEMProofTrace.traceInv9

end MLS.TreeKEM
