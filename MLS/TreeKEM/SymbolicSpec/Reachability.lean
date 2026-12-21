module

public import MLS.TreeKEM.SymbolicSpec.Traceful.CreateGroup
public import MLS.TreeKEM.SymbolicSpec.Traceful.GenerateKeyPackage
public import MLS.TreeKEM.SymbolicSpec.Traceful.GenerateUpdateProposal
public import MLS.TreeKEM.SymbolicSpec.Traceful.ProcessProposal
public import MLS.TreeKEM.SymbolicSpec.Traceful.GenerateCommitWelcome
public import MLS.TreeKEM.SymbolicSpec.Traceful.ProcessCommit
public import MLS.TreeKEM.SymbolicSpec.Traceful.ProcessWelcome
public import DY.Trace.Reachability
public meta import DY.Meta.CombineMacro

/-!
The reachability configuration of TreeKEM (not in MLS*, which states its security theorem on traces
satisfying the trace invariant): the actions that the attacker can trigger.

- The network: the attacker sends any message it knows (`Network`).
- The attacker samples randomness (`DY.Random`).
- The honest participants: they create their signature key (`mkSignatureKey`) and initialize their states
  (`initializeAsCache`, `initializeKeyPackageStore`, `initializeProposalCache`, `initializeUpdateCache`,
  `initializePskStore`), verify credentials (`MLS.TreeSync.verifyCredential`), and run the traceful functions of TreeKEM
  (`createGroup`, `generateKeyPackage`, `generateUpdateProposal`, `processProposal`, `createCommitAndWelcome`,
  `processCommit`, `processWelcome`). Their arguments (principal, handles of states and messages) are chosen
  by the attacker.
- The compromise of every state type of TreeSync and TreeKEM (`compromiseState`).

The other functions of the specifications (e.g. the TreeSync API, `storePsk`) are only called by these functions.
-/

namespace MLS.TreeKEM

open DY
open MLS MLS.TreeSync MLS.Bootstrap
open DySlop.Map (Map)

variable [HasSymbolicBytes] [ExecTrace.Def] [HasTreeSyncExecTrace tkt] [HasTreeKEMExecTrace]

/-! ## Reachability configuration -/

section Reachability

variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

-- The reachability configurations are exposed, as in DyLean's examples:
-- `combine%` compiles them into the `TransitionSystem` instance, and
-- the proofs that reachable traces satisfy the invariant unfold them.
@[expose] public section

def mkSignatureKey.transitionSystem: TransitionSystem :=
  .make (fun me => mkSignatureKey me)
def initializeAsCache.transitionSystem: TransitionSystem :=
  .make (fun me => initializeAsCache me)
def initializeKeyPackageStore.transitionSystem: TransitionSystem :=
  .make (fun me => initializeKeyPackageStore me)
def initializeProposalCache.transitionSystem: TransitionSystem :=
  .make (fun me => initializeProposalCache me)
def initializeUpdateCache.transitionSystem: TransitionSystem :=
  .make (fun me => initializeUpdateCache me)
def initializePskStore.transitionSystem: TransitionSystem :=
  .make (fun me => initializePskStore me)
def verifyCredential.transitionSystem: TransitionSystem :=
  .make (fun (me, authServiceSid, who, whoSignatureKeySid) => verifyCredential me authServiceSid who whoSignatureKeySid)
def createGroup.transitionSystem: TransitionSystem :=
  .make (fun (me, mySignatureKeySid, authServiceSid, leafNodeSkeletonTs) =>
    createGroup me mySignatureKeySid authServiceSid leafNodeSkeletonTs)
def generateKeyPackage.transitionSystem: TransitionSystem :=
  .make (fun (me, keyPackageSkeletonTs, signatureKeySid, keyPackageStoreSid) =>
    generateKeyPackage me keyPackageSkeletonTs signatureKeySid keyPackageStoreSid)
def generateUpdateProposal.transitionSystem: TransitionSystem :=
  .make (fun (me, updateCacheSid, groupStateSid, leafNodeSkeletonTs, signatureKeySid) =>
    generateUpdateProposal me updateCacheSid groupStateSid leafNodeSkeletonTs signatureKeySid)
def processProposal.transitionSystem: TransitionSystem :=
  .make (fun (me, proposalCacheSid, proposalTs, sender) => processProposal me proposalCacheSid proposalTs sender)
def createCommitAndWelcome.transitionSystem: TransitionSystem :=
  .make (fun (me, authServiceSid, proposalCacheSid, updateCacheSid, pskStoreSid, groupStateSid, messageSkeletonTs) =>
    createCommitAndWelcome me authServiceSid proposalCacheSid updateCacheSid pskStoreSid groupStateSid messageSkeletonTs)
def processCommit.transitionSystem: TransitionSystem :=
  .make (fun (me, authServiceSid, proposalCacheSid, updateCacheSid, pskStoreSid, groupStateSid, commitTs) =>
    processCommit me authServiceSid proposalCacheSid updateCacheSid pskStoreSid groupStateSid commitTs)
def processWelcome.transitionSystem: TransitionSystem :=
  .make (fun (me, keyPackageStoreSid, authServiceSid, pskStoreSid, welcomeTs, ratchetTreeTs) =>
    processWelcome me keyPackageStoreSid authServiceSid pskStoreSid welcomeTs ratchetTreeTs)

/-- The attacker compromises a state of type `StateT` (given its handle). -/
def compromiseState.transitionSystem (StateT: Type) [Comparse.ParseableSerializable StateT]
  [ExecTrace has% PersistentLocalState.CompromisableState StateT]: TransitionSystem :=
  .make (fun handle => PersistentLocalState.compromise StateT handle)

end

/--
The transitions of the top-level protocol, spliced (`...transitions`) by `combine%`
(into `TransitionSystem` here, and `Trace.invariant_of_reachable` in `MLS.TreeKEM.SymbolicSpecProofs.Reachability`).
-/
public
combine% def transitions :=
  Network,
  DY.Random,
  mkSignatureKey,
  initializeAsCache,
  initializeKeyPackageStore,
  initializeProposalCache,
  initializeUpdateCache,
  initializePskStore,
  verifyCredential,
  createGroup,
  generateKeyPackage,
  generateUpdateProposal,
  processProposal,
  createCommitAndWelcome,
  processCommit,
  processWelcome,
  compromiseState TreeSyncSignatureKeyState,
  compromiseState (TreeSyncPublicState tkt),
  compromiseState (Map AsCacheKey AsCacheValue),
  compromiseState (Map GroupManagerKey GroupManagerValue),
  compromiseState (Map (KeyPackage Bytes tkt) KeyPackageManagerValue),
  compromiseState TreeKEMNodeKeysState,
  compromiseState TreeKEMEpochSecret,
  compromiseState BareTreeSyncTreeKEMState,
  compromiseState OnePskState,
  compromiseState (Map PskStoreKey PskStoreValue),
  compromiseState (Map ProposalCacheKey ProposalAndSender),
  compromiseState (Map UpdateCacheKey UpdateCacheValue),
  compromiseState BootstrapInitKeyState,
  compromiseState KeyPackageStorePre

combine% part TransitionSystem from ...transitions

end Reachability

end MLS.TreeKEM
