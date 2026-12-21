module

public import MLS.TreeKEM.SymbolicSpec.Reachability
public import MLS.TreeKEM.SymbolicSpecProofs.Traceful.ProtocolInvariants
public import MLS.TreeKEM.SymbolicSpecProofs.Traceful.CreateGroup
public import MLS.TreeKEM.SymbolicSpecProofs.Traceful.GenerateKeyPackage
public import MLS.TreeKEM.SymbolicSpecProofs.Traceful.GenerateUpdateProposal
public import MLS.TreeKEM.SymbolicSpecProofs.Traceful.ProcessProposal
public import MLS.TreeKEM.SymbolicSpecProofs.Traceful.GenerateCommitWelcome
public import MLS.TreeKEM.SymbolicSpecProofs.Traceful.ProcessCommit
public import MLS.TreeKEM.SymbolicSpecProofs.Traceful.ProcessWelcome
public import MLS.TreeSync.SymbolicProofs.State.SignatureKey
public import MLS.TreeSync.SymbolicProofs.State.AuthServiceCache
public import MLS.Bootstrap.SymbolicProofs.State.KeyPackageStore
public import MLS.TreeKEM.SymbolicProofs.State.ProposalCache
public import MLS.TreeKEM.SymbolicProofs.State.UpdateCache
public import MLS.TreeKEM.SymbolicProofs.State.PSKStore
public import DY.Trace.ReachabilityTheorem
public meta import DY.Meta.CombineMacro

/-!
Reachable traces satisfy the trace invariant (not in MLS*, see `MLS.TreeKEM.SymbolicSpec.Reachability`):
every action of the reachability configuration `MLS.TreeKEM.transitionSystem` preserves the trace invariant,
by the Hoare triples of the traceful functions (`createGroup.proof`, …).
Hence `Trace.invariant_of_reachable MLS.TreeKEM.transitionSystem` turns the security theorem
(stated on proof traces satisfying the invariant) into a theorem on reachable execution traces.

As the security theorem, it is stated on the top-level instances (`ProtocolInvariants.lean`).
-/

namespace MLS.TreeKEM

open DY
open MLS MLS.TreeSync MLS.Bootstrap
open DySlop.Map (Map)

section ReachabilityImpliesInvariant

public instance: Trace.invariant_of_reachable.Part mkSignatureKey.transitionSystem :=
  .mk (fun me => mkSignatureKey.proof me)
public instance: Trace.invariant_of_reachable.Part initializeAsCache.transitionSystem :=
  .mk (fun me => initializeAsCache.proof me)
public instance: Trace.invariant_of_reachable.Part initializeKeyPackageStore.transitionSystem :=
  .mk (fun me => initializeKeyPackageStore.proof me)
public instance: Trace.invariant_of_reachable.Part initializeProposalCache.transitionSystem :=
  .mk (fun me => initializeProposalCache.proof me)
public instance: Trace.invariant_of_reachable.Part initializeUpdateCache.transitionSystem :=
  .mk (fun me => initializeUpdateCache.proof me)
public instance: Trace.invariant_of_reachable.Part initializePskStore.transitionSystem :=
  .mk (fun me => initializePskStore.proof me)
public instance: Trace.invariant_of_reachable.Part verifyCredential.transitionSystem :=
  .mk (fun (me, authServiceSid, who, whoSignatureKeySid) => verifyCredential.proof me authServiceSid who whoSignatureKeySid)
public instance: Trace.invariant_of_reachable.Part createGroup.transitionSystem :=
  .mk (fun (me, mySignatureKeySid, authServiceSid, leafNodeSkeletonTs) =>
    createGroup.proof me mySignatureKeySid authServiceSid leafNodeSkeletonTs)
public instance: Trace.invariant_of_reachable.Part generateKeyPackage.transitionSystem :=
  .mk (fun (me, keyPackageSkeletonTs, signatureKeySid, keyPackageStoreSid) =>
    generateKeyPackage.proof me keyPackageSkeletonTs signatureKeySid keyPackageStoreSid)
public instance: Trace.invariant_of_reachable.Part generateUpdateProposal.transitionSystem :=
  .mk (fun (me, updateCacheSid, groupStateSid, leafNodeSkeletonTs, signatureKeySid) =>
    generateUpdateProposal.proof me updateCacheSid groupStateSid leafNodeSkeletonTs signatureKeySid)
public instance: Trace.invariant_of_reachable.Part processProposal.transitionSystem :=
  .mk (fun (me, proposalCacheSid, proposalTs, sender) => processProposal.proof me proposalCacheSid proposalTs sender)
public instance: Trace.invariant_of_reachable.Part createCommitAndWelcome.transitionSystem :=
  .mk (fun (me, authServiceSid, proposalCacheSid, updateCacheSid, pskStoreSid, groupStateSid, messageSkeletonTs) =>
    createCommitAndWelcome.proof me authServiceSid proposalCacheSid updateCacheSid pskStoreSid groupStateSid
      messageSkeletonTs)
public instance: Trace.invariant_of_reachable.Part processCommit.transitionSystem :=
  .mk (fun (me, authServiceSid, proposalCacheSid, updateCacheSid, pskStoreSid, groupStateSid, commitTs) =>
    processCommit.proof me authServiceSid proposalCacheSid updateCacheSid pskStoreSid groupStateSid commitTs)
public instance: Trace.invariant_of_reachable.Part processWelcome.transitionSystem :=
  .mk (fun (me, keyPackageStoreSid, authServiceSid, pskStoreSid, welcomeTs, ratchetTreeTs) =>
    processWelcome.proof me keyPackageStoreSid authServiceSid pskStoreSid welcomeTs ratchetTreeTs)

public instance (StateT: Type) [Comparse.ParseableSerializable StateT]
  [ExecTrace has% PersistentLocalState.CompromisableState StateT]
  [ProofTrace has% PersistentLocalState.CompromisableState StateT]
  [PersistentLocalState.CompromisableLocalStateInv StateT]
  [Trace.Invariant has% PersistentLocalState.CompromisableState StateT]:
  Trace.invariant_of_reachable.Part (compromiseState.transitionSystem StateT) :=
  .mk (fun handle => PersistentLocalState.compromise.proof handle)

#combine into Trace.invariant_of_reachable from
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

end ReachabilityImpliesInvariant

end MLS.TreeKEM
