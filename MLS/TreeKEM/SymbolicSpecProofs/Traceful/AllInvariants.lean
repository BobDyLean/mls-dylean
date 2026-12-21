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
combine% class HasTreeKEMProofTrace [HasSymbolicInvariants] [Trace.Invariant.Def] [HasTreeSyncExecTrace tkt] [HasTreeKEMExecTrace] where
  [ProofTrace has% Network]
  [Trace.Invariant has% Network]
  [ProofTrace has% CompromisableState TreeKEMNodeKeysState]
  [Trace.Invariant has% CompromisableState TreeKEMNodeKeysState]
  [ProofTrace has% CompromisableState TreeKEMEpochSecret]
  [Trace.Invariant has% CompromisableState TreeKEMEpochSecret]
  [ProofTrace has% CompromisableState BareTreeSyncTreeKEMState]
  [Trace.Invariant has% CompromisableState BareTreeSyncTreeKEMState]
  [ProofTrace has% CompromisableState OnePskState]
  [Trace.Invariant has% CompromisableState OnePskState]
  [ProofTrace has% CompromisableState (Map PskStoreKey PskStoreValue)]
  [Trace.Invariant has% CompromisableState (Map PskStoreKey PskStoreValue)]
  [ProofTrace has% CompromisableState (Map ProposalCacheKey ProposalAndSender)]
  [Trace.Invariant has% CompromisableState (Map ProposalCacheKey ProposalAndSender)]
  [ProofTrace has% CompromisableState (Map UpdateCacheKey UpdateCacheValue)]
  [Trace.Invariant has% CompromisableState (Map UpdateCacheKey UpdateCacheValue)]
  [ProofTrace has% CompromisableState BootstrapInitKeyState]
  [Trace.Invariant has% CompromisableState BootstrapInitKeyState]
  [ProofTrace has% CompromisableState KeyPackageStorePre]
  [Trace.Invariant has% CompromisableState KeyPackageStorePre]

end MLS.TreeKEM
