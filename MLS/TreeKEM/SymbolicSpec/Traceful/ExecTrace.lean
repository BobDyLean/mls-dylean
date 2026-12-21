module

public import MLS.TreeSync.SymbolicSpec.API
public import MLS.TreeSync.SymbolicSpec.Event.LeafNodeHasBeenVerified
public import MLS.Bootstrap.SymbolicSpec.KeyPackage
public import MLS.Bootstrap.SymbolicSpec.State.KeyPackageStore
public import MLS.TreeKEM.SymbolicSpec.State.API
public import MLS.TreeKEM.SymbolicSpec.State.PSKStore
public import MLS.TreeKEM.SymbolicSpec.State.ProposalCache
public import MLS.TreeKEM.SymbolicSpec.State.UpdateCache
public import MLS.TreeKEM.SymbolicSpec.EpochEvent
public import DY.Actions.Network

/-!
The trace entries used by the traceful functions of TreeKEM (`MLS.TreeKEM.SymbolicSpec.Traceful.*`),
bundled in a typeclass whose fields are scoped instances in the namespace `MLS.TreeKEM`
(the TreeSync ones are in `HasTreeSyncExecTrace tkt`).
The top-level protocol provides it after combining the corresponding trace entries
(`instance: HasTreeKEMExecTrace where`).
-/

namespace MLS.TreeKEM

open DY
open MLS MLS.TreeSync MLS.Bootstrap
open DySlop.Map (Map)

public
combine% class HasTreeKEMExecTrace [HasSymbolicBytes] [ExecTrace.Def] where
  [ExecTrace has% Network]
  [ExecTrace has% PersistentLocalState.CompromisableState TreeKEMNodeKeysState]
  [ExecTrace has% PersistentLocalState.CompromisableState TreeKEMEpochSecret]
  [ExecTrace has% PersistentLocalState.CompromisableState BareTreeSyncTreeKEMState]
  [ExecTrace has% PersistentLocalState.CompromisableState OnePskState]
  [ExecTrace has% PersistentLocalState.CompromisableState (Map PskStoreKey PskStoreValue)]
  [ExecTrace has% PersistentLocalState.CompromisableState (Map ProposalCacheKey ProposalAndSender)]
  [ExecTrace has% PersistentLocalState.CompromisableState (Map UpdateCacheKey UpdateCacheValue)]
  [ExecTrace has% PersistentLocalState.CompromisableState BootstrapInitKeyState]
  [ExecTrace has% PersistentLocalState.CompromisableState KeyPackageStorePre]
  [ExecTrace has% ProtocolEvent IAmInGroup]
  [ExecTrace has% ProtocolEvent KeyPackageHasBeenVerified]
  [ExecTrace has% ProtocolEvent (LeafNodeHasBeenVerified tkt)]

/--
The trace entries of the top-level protocol (TreeSync and TreeKEM), spliced (`...TraceParts`) by its `combine%` commands.
The names are resolved where they are spliced: they assume `open DY MLS MLS.TreeSync MLS.Bootstrap` and `open DySlop.Map (Map)`.
-/
public
combine% def TraceParts :=
  Network,
  DY.Random,
  PersistentLocalState.CompromisableState TreeSyncSignatureKeyState,
  PersistentLocalState.CompromisableState (TreeSyncPublicState TreeKEM.tkt),
  PersistentLocalState.CompromisableState (Map AsCacheKey AsCacheValue),
  PersistentLocalState.CompromisableState (Map GroupManagerKey GroupManagerValue),
  PersistentLocalState.CompromisableState (Map (KeyPackage Bytes TreeKEM.tkt) KeyPackageManagerValue),
  ProtocolEvent (LeafNodeSignedEvent TreeKEM.tkt),
  ProtocolEvent (GroupHasTreeEvent TreeKEM.tkt),
  PersistentLocalState.CompromisableState TreeKEMNodeKeysState,
  PersistentLocalState.CompromisableState TreeKEMEpochSecret,
  PersistentLocalState.CompromisableState BareTreeSyncTreeKEMState,
  PersistentLocalState.CompromisableState OnePskState,
  PersistentLocalState.CompromisableState (Map PskStoreKey PskStoreValue),
  PersistentLocalState.CompromisableState (Map ProposalCacheKey ProposalAndSender),
  PersistentLocalState.CompromisableState (Map UpdateCacheKey UpdateCacheValue),
  PersistentLocalState.CompromisableState BootstrapInitKeyState,
  PersistentLocalState.CompromisableState KeyPackageStorePre,
  ProtocolEvent IAmInGroup,
  ProtocolEvent KeyPackageHasBeenVerified,
  ProtocolEvent (LeafNodeHasBeenVerified TreeKEM.tkt)

end MLS.TreeKEM
