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
class HasTreeKEMExecTrace [HasSymbolicBytes] [ExecTrace.Def] where
  [traceExec0: ExecTrace has% Network]
  [traceExec1: ExecTrace has% PersistentLocalState.CompromisableState TreeKEMNodeKeysState]
  [traceExec2: ExecTrace has% PersistentLocalState.CompromisableState TreeKEMEpochSecret]
  [traceExec3: ExecTrace has% PersistentLocalState.CompromisableState BareTreeSyncTreeKEMState]
  [traceExec4: ExecTrace has% PersistentLocalState.CompromisableState OnePskState]
  [traceExec5: ExecTrace has% PersistentLocalState.CompromisableState (Map PskStoreKey PskStoreValue)]
  [traceExec6: ExecTrace has% PersistentLocalState.CompromisableState (Map ProposalCacheKey ProposalAndSender)]
  [traceExec7: ExecTrace has% PersistentLocalState.CompromisableState (Map UpdateCacheKey UpdateCacheValue)]
  [traceExec8: ExecTrace has% PersistentLocalState.CompromisableState BootstrapInitKeyState]
  [traceExec9: ExecTrace has% PersistentLocalState.CompromisableState KeyPackageStorePre]
  [traceExec10: ExecTrace has% ProtocolEvent IAmInGroup]
  [traceExec11: ExecTrace has% ProtocolEvent KeyPackageHasBeenVerified]
  [traceExec12: ExecTrace has% ProtocolEvent (LeafNodeHasBeenVerified tkt)]

attribute [reducible, scoped instance] HasTreeKEMExecTrace.traceExec0
attribute [reducible, scoped instance] HasTreeKEMExecTrace.traceExec1
attribute [reducible, scoped instance] HasTreeKEMExecTrace.traceExec2
attribute [reducible, scoped instance] HasTreeKEMExecTrace.traceExec3
attribute [reducible, scoped instance] HasTreeKEMExecTrace.traceExec4
attribute [reducible, scoped instance] HasTreeKEMExecTrace.traceExec5
attribute [reducible, scoped instance] HasTreeKEMExecTrace.traceExec6
attribute [reducible, scoped instance] HasTreeKEMExecTrace.traceExec7
attribute [reducible, scoped instance] HasTreeKEMExecTrace.traceExec8
attribute [reducible, scoped instance] HasTreeKEMExecTrace.traceExec9
attribute [reducible, scoped instance] HasTreeKEMExecTrace.traceExec10
attribute [reducible, scoped instance] HasTreeKEMExecTrace.traceExec11
attribute [reducible, scoped instance] HasTreeKEMExecTrace.traceExec12

end MLS.TreeKEM
