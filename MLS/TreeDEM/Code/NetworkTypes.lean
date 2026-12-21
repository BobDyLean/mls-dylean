module

public import MLS.Bootstrap.Code.NetworkTypes

/-!
Port of `MLS.TreeDEM.NetworkTypes`.
-/

namespace MLS.TreeDEM

open Comparse
open MLS
open MLS.TreeSync
open MLS.TreeKEM
open MLS.Bootstrap

variable {Bytes: Type} [BytesLike Bytes]

/-! ## Proposals -/

/--
struct {
    KeyPackage key_package;
} Add;
-/
public
structure Add (Bytes: Type) [BytesLike Bytes] where
  keyPackage: KeyPackage Bytes tkt

public
instance: IsLeftInverse (Add.keyPackage (Bytes := Bytes)) Add.mk := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (Add.keyPackage (Bytes := Bytes)) Add.mk := ⟨by intro _; rfl⟩

public
def Add.mf: NonExtensibleMessageFormat Bytes (Add Bytes) :=
  .isomorphic (KeyPackage.mf tkt) Add.mk Add.keyPackage
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem Add.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: Add Bytes):
  (Add.mf (Bytes := Bytes)).Wf pred x = (KeyPackage.mf tkt).Wf pred x.keyPackage
:= by
  simp [Add.mf]

/--
struct {
    LeafNode leaf_node;
} Update;
-/
public
structure Update (Bytes: Type) [BytesLike Bytes] where
  leafNode: LeafNode Bytes tkt

public
instance: IsLeftInverse (Update.leafNode (Bytes := Bytes)) Update.mk := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (Update.leafNode (Bytes := Bytes)) Update.mk := ⟨by intro _; rfl⟩

public
def Update.mf: NonExtensibleMessageFormat Bytes (Update Bytes) :=
  .isomorphic (LeafNode.mf tkt) Update.mk Update.leafNode
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem Update.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: Update Bytes):
  (Update.mf (Bytes := Bytes)).Wf pred x = (LeafNode.mf tkt).Wf pred x.leafNode
:= by
  simp [Update.mf]

/--
struct {
    uint32 removed;
} Remove;
-/
public
structure Remove where
  removed: UInt32

public
instance: IsLeftInverse Remove.removed Remove.mk := ⟨by intro _; rfl⟩
public
instance: IsRightInverse Remove.removed Remove.mk := ⟨by intro _; rfl⟩

public
def Remove.mf: NonExtensibleMessageFormat Bytes Remove :=
  .isomorphic .uint32BE Remove.mk Remove.removed
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem Remove.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: Remove):
  (Remove.mf (Bytes := Bytes)).Wf pred x = True
:= by
  simp [Remove.mf]

/--
struct {
    PreSharedKeyID psk;
} PreSharedKey;
-/
public
structure PreSharedKey (Bytes: Type) [BytesLike Bytes] where
  psk: PreSharedKeyId Bytes

public
instance: IsLeftInverse (PreSharedKey.psk (Bytes := Bytes)) PreSharedKey.mk := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (PreSharedKey.psk (Bytes := Bytes)) PreSharedKey.mk := ⟨by intro _; rfl⟩

public
def PreSharedKey.mf: NonExtensibleMessageFormat Bytes (PreSharedKey Bytes) :=
  .isomorphic PreSharedKeyId.mf PreSharedKey.mk PreSharedKey.psk
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem PreSharedKey.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: PreSharedKey Bytes):
  (PreSharedKey.mf (Bytes := Bytes)).Wf pred x = PreSharedKeyId.mf.Wf pred x.psk
:= by
  simp [PreSharedKey.mf]

/--
struct {
    opaque group_id<V>;
    ProtocolVersion version;
    CipherSuite cipher_suite;
    Extension extensions<V>;
} ReInit;
-/
public
structure Reinit (Bytes: Type) [BytesLike Bytes] where
  groupId: MlsBytes Bytes
  version: ProtocolVersion
  cipherSuite: CipherSuite
  extensions: MlsList (Extension.mf (Bytes := Bytes))

namespace Reinit

public
abbrev Raw (Bytes: Type) [BytesLike Bytes] :=
  MlsBytes Bytes × ProtocolVersion × CipherSuite × MlsList (Extension.mf (Bytes := Bytes))

public
def f: Raw Bytes → Reinit Bytes :=
  fun (groupId, version, cipherSuite, extensions) => { groupId, version, cipherSuite, extensions }

public
def g: Reinit Bytes → Raw Bytes :=
  fun { groupId, version, cipherSuite, extensions } => (groupId, version, cipherSuite, extensions)

public
instance: IsLeftInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩

end Reinit

public
def Reinit.mf: NonExtensibleMessageFormat Bytes (Reinit Bytes) :=
  .isomorphic
    (.prod MlsBytes.mf (.prod ProtocolVersion.mf (.prod CipherSuite.mf (MlsList.mf Extension.mf))))
    Reinit.f Reinit.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem Reinit.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: Reinit Bytes):
  (Reinit.mf (Bytes := Bytes)).Wf pred x = (
    pred x.groupId.val ∧ ∀ e ∈ x.extensions.val, Extension.mf.Wf pred e
  )
:= by
  simp [Reinit.mf, Reinit.g]

/--
struct {
  opaque kem_output<V>;
} ExternalInit;
-/
public
structure ExternalInit (Bytes: Type) [BytesLike Bytes] where
  kemOutput: MlsBytes Bytes

public
instance: IsLeftInverse (ExternalInit.kemOutput (Bytes := Bytes)) ExternalInit.mk := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (ExternalInit.kemOutput (Bytes := Bytes)) ExternalInit.mk := ⟨by intro _; rfl⟩

public
def ExternalInit.mf: NonExtensibleMessageFormat Bytes (ExternalInit Bytes) :=
  .isomorphic MlsBytes.mf ExternalInit.mk ExternalInit.kemOutput
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem ExternalInit.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: ExternalInit Bytes):
  (ExternalInit.mf (Bytes := Bytes)).Wf pred x = pred x.kemOutput.val
:= by
  simp [ExternalInit.mf]

/--
struct {
  Extension extensions<V>;
} GroupContextExtensions;
-/
public
structure GroupContextExtensions (Bytes: Type) [BytesLike Bytes] where
  extensions: MlsList (Extension.mf (Bytes := Bytes))

public
instance: IsLeftInverse (GroupContextExtensions.extensions (Bytes := Bytes)) GroupContextExtensions.mk := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (GroupContextExtensions.extensions (Bytes := Bytes)) GroupContextExtensions.mk := ⟨by intro _; rfl⟩

public
def GroupContextExtensions.mf: NonExtensibleMessageFormat Bytes (GroupContextExtensions Bytes) :=
  .isomorphic (MlsList.mf Extension.mf) GroupContextExtensions.mk GroupContextExtensions.extensions
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem GroupContextExtensions.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: GroupContextExtensions Bytes):
  (GroupContextExtensions.mf (Bytes := Bytes)).Wf pred x = ∀ e ∈ x.extensions.val, Extension.mf.Wf pred e
:= by
  simp [GroupContextExtensions.mf]

/-! ## Refs -/

/--
opaque HashReference<V>;

HashReference ProposalRef;
-/
public
abbrev ProposalRef (Bytes: Type) [BytesLike Bytes] := MlsBytes Bytes

public
def ProposalRef.mf: NonExtensibleMessageFormat Bytes (ProposalRef Bytes) := MlsBytes.mf
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem ProposalRef.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: ProposalRef Bytes):
  (ProposalRef.mf (Bytes := Bytes)).Wf pred x = pred x.val
:= by
  simp [ProposalRef.mf]

/-! ## Message framing -/

/-- uint16 ProposalType; -/
public
inductive Proposal (Bytes: Type) [BytesLike Bytes] where
  | add: Add Bytes → Proposal Bytes
  | update: Update Bytes → Proposal Bytes
  | remove: Remove → Proposal Bytes
  | psk: PreSharedKey Bytes → Proposal Bytes
  | reinit: Reinit Bytes → Proposal Bytes
  | externalInit: ExternalInit Bytes → Proposal Bytes
  | groupContextExtensions: GroupContextExtensions Bytes → Proposal Bytes

namespace Proposal

@[expose]
public
def internalType (Bytes: Type) [BytesLike Bytes]: ProposalType → Type
  | .add => Add Bytes
  | .update => Update Bytes
  | .remove => Remove
  | .psk => PreSharedKey Bytes
  | .reinit => Reinit Bytes
  | .externalInit => ExternalInit Bytes
  | .groupContextExtensions => GroupContextExtensions Bytes
  | .reserved | .unknown .. => Empty

@[expose]
public
def internalType.mf: (t: ProposalType) → NonExtensibleMessageFormat Bytes (internalType Bytes t)
  | .add => Add.mf
  | .update => Update.mf
  | .remove => Remove.mf
  | .psk => PreSharedKey.mf
  | .reinit => Reinit.mf
  | .externalInit => ExternalInit.mf
  | .groupContextExtensions => GroupContextExtensions.mf
  | .reserved | .unknown .. => .empty

public
instance: ∀ t, (internalType.mf (Bytes := Bytes) t).IsUnambiguous
  | .add | .update | .remove | .psk | .reinit | .externalInit | .groupContextExtensions
  | .reserved | .unknown .. => by
    dsimp only [internalType.mf, internalType]
    infer_instance

public
instance: ∀ t, (internalType.mf (Bytes := Bytes) t).HasUniqueRepresentation
  | .add | .update | .remove | .psk | .reinit | .externalInit | .groupContextExtensions
  | .reserved | .unknown .. => by
    dsimp only [internalType.mf, internalType]
    infer_instance

public
def f: (t: ProposalType) × internalType Bytes t → Proposal Bytes
  | ⟨.add, x⟩ => .add x
  | ⟨.update, x⟩ => .update x
  | ⟨.remove, x⟩ => .remove x
  | ⟨.psk, x⟩ => .psk x
  | ⟨.reinit, x⟩ => .reinit x
  | ⟨.externalInit, x⟩ => .externalInit x
  | ⟨.groupContextExtensions, x⟩ => .groupContextExtensions x
  | ⟨.reserved, x⟩ | ⟨.unknown .., x⟩ => nomatch x

public
def g: Proposal Bytes → (t: ProposalType) × internalType Bytes t
  | .add x => ⟨.add, x⟩
  | .update x => ⟨.update, x⟩
  | .remove x => ⟨.remove, x⟩
  | .psk x => ⟨.psk, x⟩
  | .reinit x => ⟨.reinit, x⟩
  | .externalInit x => ⟨.externalInit, x⟩
  | .groupContextExtensions x => ⟨.groupContextExtensions, x⟩

public
instance: IsLeftInverse (g (Bytes := Bytes)) f := ⟨by
  intro ⟨t, x⟩; cases t <;> first | rfl | exact nomatch x⟩
public
instance: IsRightInverse (g (Bytes := Bytes)) f := ⟨by intro x; cases x <;> rfl⟩

end Proposal

public
def Proposal.mf: NonExtensibleMessageFormat Bytes (Proposal Bytes) :=
  .isomorphic (.sigma ProposalType.mf Proposal.internalType.mf) Proposal.f Proposal.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem Proposal.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: Proposal Bytes):
  (Proposal.mf (Bytes := Bytes)).Wf pred x = (
    match x with
    | .add x => Add.mf.Wf pred x
    | .update x => Update.mf.Wf pred x
    | .remove _ => True
    | .psk x => PreSharedKey.mf.Wf pred x
    | .reinit x => Reinit.mf.Wf pred x
    | .externalInit x => ExternalInit.mf.Wf pred x
    | .groupContextExtensions x => GroupContextExtensions.mf.Wf pred x
  )
:= by
  cases x <;> simp [Proposal.mf, Proposal.g] <;> simp [Proposal.internalType.mf, Proposal.internalType]

/--
enum {
  reserved(0),
  proposal(1),
  reference(2),
  (255)
} ProposalOrRefType;
-/
public
inductive ProposalOrRefType where
  | proposal
  | reference
deriving DecidableEq

public
def ProposalOrRefType.ofUInt8 (n: UInt8): Option ProposalOrRefType :=
  match n with
  | 1 => some .proposal
  | 2 => some .reference
  | _ => none

public
def ProposalOrRefType.toUInt8: ProposalOrRefType → UInt8
  | .proposal => 1
  | .reference => 2

public
instance: IsPartialLeftInverse ProposalOrRefType.toUInt8 ProposalOrRefType.ofUInt8 where
  left_inv n := by grind [ProposalOrRefType.ofUInt8, ProposalOrRefType.toUInt8]

public
instance: IsPartialRightInverse ProposalOrRefType.toUInt8 ProposalOrRefType.ofUInt8 where
  right_inv x := by cases x <;> rfl

public
def ProposalOrRefType.mf: NonExtensibleMessageFormat Bytes ProposalOrRefType :=
  .partiallyIsomorphic .uint8 ProposalOrRefType.ofUInt8 ProposalOrRefType.toUInt8
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem ProposalOrRefType.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: ProposalOrRefType):
  (ProposalOrRefType.mf (Bytes := Bytes)).Wf pred x = True
:= by
  simp [ProposalOrRefType.mf]

/--
struct {
  ProposalOrRefType type;
  select (ProposalOrRef.type) {
    case proposal:  Proposal proposal;
    case reference: ProposalRef reference;
  };
} ProposalOrRef;
-/
public
inductive ProposalOrRef (Bytes: Type) [BytesLike Bytes] where
  | proposal: Proposal Bytes → ProposalOrRef Bytes
  | reference: ProposalRef Bytes → ProposalOrRef Bytes

namespace ProposalOrRef

@[expose]
public
def internalType (Bytes: Type) [BytesLike Bytes]: ProposalOrRefType → Type
  | .proposal => Proposal Bytes
  | .reference => ProposalRef Bytes

@[expose]
public
def internalType.mf: (t: ProposalOrRefType) → NonExtensibleMessageFormat Bytes (internalType Bytes t)
  | .proposal => Proposal.mf
  | .reference => ProposalRef.mf

public
instance: ∀ t, (internalType.mf (Bytes := Bytes) t).IsUnambiguous
  | .proposal | .reference => by
    dsimp only [internalType.mf, internalType]
    infer_instance

public
instance: ∀ t, (internalType.mf (Bytes := Bytes) t).HasUniqueRepresentation
  | .proposal | .reference => by
    dsimp only [internalType.mf, internalType]
    infer_instance

public
def f: (t: ProposalOrRefType) × internalType Bytes t → ProposalOrRef Bytes
  | ⟨.proposal, x⟩ => .proposal x
  | ⟨.reference, x⟩ => .reference x

public
def g: ProposalOrRef Bytes → (t: ProposalOrRefType) × internalType Bytes t
  | .proposal x => ⟨.proposal, x⟩
  | .reference x => ⟨.reference, x⟩

public
instance: IsLeftInverse (g (Bytes := Bytes)) f := ⟨by intro ⟨t, _⟩; cases t <;> rfl⟩
public
instance: IsRightInverse (g (Bytes := Bytes)) f := ⟨by intro x; cases x <;> rfl⟩

end ProposalOrRef

public
def ProposalOrRef.mf: NonExtensibleMessageFormat Bytes (ProposalOrRef Bytes) :=
  .isomorphic (.sigma ProposalOrRefType.mf ProposalOrRef.internalType.mf) ProposalOrRef.f ProposalOrRef.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem ProposalOrRef.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: ProposalOrRef Bytes):
  (ProposalOrRef.mf (Bytes := Bytes)).Wf pred x = (
    match x with
    | .proposal p => Proposal.mf.Wf pred p
    | .reference r => pred r.val
  )
:= by
  cases x <;> simp [ProposalOrRef.mf, ProposalOrRef.g] <;> simp [ProposalOrRef.internalType.mf, ProposalOrRef.internalType]

/--
struct {
    ProposalOrRef proposals<V>;
    optional<UpdatePath> path;
} Commit;
-/
public
structure Commit (Bytes: Type) [BytesLike Bytes] where
  proposals: MlsList (ProposalOrRef.mf (Bytes := Bytes))
  path: Option (UpdatePath Bytes)

public
def Commit.f: MlsList (ProposalOrRef.mf (Bytes := Bytes)) × Option (UpdatePath Bytes) → Commit Bytes :=
  fun (proposals, path) => { proposals, path }

public
def Commit.g: Commit Bytes → MlsList (ProposalOrRef.mf (Bytes := Bytes)) × Option (UpdatePath Bytes) :=
  fun { proposals, path } => (proposals, path)

public
instance: IsLeftInverse (Commit.g (Bytes := Bytes)) Commit.f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (Commit.g (Bytes := Bytes)) Commit.f := ⟨by intro _; rfl⟩

public
def Commit.mf: NonExtensibleMessageFormat Bytes (Commit Bytes) :=
  .isomorphic (.prod (MlsList.mf ProposalOrRef.mf) (MlsOption.mf UpdatePath.mf)) Commit.f Commit.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem Commit.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: Commit Bytes):
  (Commit.mf (Bytes := Bytes)).Wf pred x = (
    (∀ p ∈ x.proposals.val, ProposalOrRef.mf.Wf pred p) ∧ (MlsOption.mf UpdatePath.mf).Wf pred x.path
  )
:= by
  simp [Commit.mf, Commit.g]

/--
enum {
    reserved(0),
    member(1),
    external(2),
    new_member_proposal(3),
    new_member_commit(4),
    (255)
} SenderType;
-/
public
inductive SenderType where
  | member
  | external
  | newMemberProposal
  | newMemberCommit
deriving DecidableEq

public
def SenderType.ofUInt8 (n: UInt8): Option SenderType :=
  match n with
  | 1 => some .member
  | 2 => some .external
  | 3 => some .newMemberProposal
  | 4 => some .newMemberCommit
  | _ => none

public
def SenderType.toUInt8: SenderType → UInt8
  | .member => 1
  | .external => 2
  | .newMemberProposal => 3
  | .newMemberCommit => 4

public
instance: IsPartialLeftInverse SenderType.toUInt8 SenderType.ofUInt8 where
  left_inv n := by grind [SenderType.ofUInt8, SenderType.toUInt8]

public
instance: IsPartialRightInverse SenderType.toUInt8 SenderType.ofUInt8 where
  right_inv x := by cases x <;> rfl

public
def SenderType.mf: NonExtensibleMessageFormat Bytes SenderType :=
  .partiallyIsomorphic .uint8 SenderType.ofUInt8 SenderType.toUInt8
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem SenderType.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: SenderType):
  (SenderType.mf (Bytes := Bytes)).Wf pred x = True
:= by
  simp [SenderType.mf]

/--
struct {
    SenderType sender_type;
    select (Sender.sender_type) {
        case member:
            uint32 leaf_index;
        case external:
            uint32 sender_index;
        case new_member_commit:
        case new_member_proposal:
            struct{};
    };
} Sender;
-/
public
inductive Sender where
  | member (leafIndex: UInt32)
  | external (senderIndex: UInt32)
  | newMemberProposal
  | newMemberCommit
deriving DecidableEq

namespace Sender

@[expose]
public
def internalType: SenderType → Type
  | .member => UInt32
  | .external => UInt32
  | .newMemberProposal => Unit
  | .newMemberCommit => Unit

@[expose]
public
def internalType.mf: (t: SenderType) → NonExtensibleMessageFormat Bytes (internalType t)
  | .member => .uint32BE
  | .external => .uint32BE
  | .newMemberProposal => .unit
  | .newMemberCommit => .unit

public
instance: ∀ t, (internalType.mf (Bytes := Bytes) t).IsUnambiguous
  | .member | .external | .newMemberProposal | .newMemberCommit => by
    dsimp only [internalType.mf, internalType]
    infer_instance

public
instance: ∀ t, (internalType.mf (Bytes := Bytes) t).HasUniqueRepresentation
  | .member | .external | .newMemberProposal | .newMemberCommit => by
    dsimp only [internalType.mf, internalType]
    infer_instance

public
def f: (t: SenderType) × internalType t → Sender
  | ⟨.member, leafIndex⟩ => .member leafIndex
  | ⟨.external, senderIndex⟩ => .external senderIndex
  | ⟨.newMemberProposal, ()⟩ => .newMemberProposal
  | ⟨.newMemberCommit, ()⟩ => .newMemberCommit

public
def g: Sender → (t: SenderType) × internalType t
  | .member leafIndex => ⟨.member, leafIndex⟩
  | .external senderIndex => ⟨.external, senderIndex⟩
  | .newMemberProposal => ⟨.newMemberProposal, ()⟩
  | .newMemberCommit => ⟨.newMemberCommit, ()⟩

public
instance: IsLeftInverse g f := ⟨by intro ⟨t, _⟩; cases t <;> rfl⟩
public
instance: IsRightInverse g f := ⟨by intro x; cases x <;> rfl⟩

end Sender

public
def Sender.mf: NonExtensibleMessageFormat Bytes Sender :=
  .isomorphic (.sigma SenderType.mf Sender.internalType.mf) Sender.f Sender.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem Sender.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: Sender):
  (Sender.mf (Bytes := Bytes)).Wf pred x = True
:= by
  cases x <;> simp [Sender.mf, Sender.g] <;> simp [Sender.internalType.mf, Sender.internalType]

/-- uint16 WireFormat; -/
public
inductive WireFormat where
  | reserved
  | mlsPublicMessage
  | mlsPrivateMessage
  | mlsWelcome
  | mlsGroupInfo
  | mlsKeyPackage
  | unknown (n: UInt16) (h: 5 < n.toNat)
deriving DecidableEq

public
def WireFormat.ofUInt16 (n: UInt16): WireFormat :=
  match _: n.toNat with
  | 0 => .reserved
  | 1 => .mlsPublicMessage
  | 2 => .mlsPrivateMessage
  | 3 => .mlsWelcome
  | 4 => .mlsGroupInfo
  | 5 => .mlsKeyPackage
  | _+6 => .unknown n (by grind)

public
def WireFormat.toUInt16: WireFormat → UInt16
  | .reserved => 0
  | .mlsPublicMessage => 1
  | .mlsPrivateMessage => 2
  | .mlsWelcome => 3
  | .mlsGroupInfo => 4
  | .mlsKeyPackage => 5
  | .unknown n _ => n

public
instance: IsLeftInverse WireFormat.toUInt16 WireFormat.ofUInt16 where
  left_inv n := by grind [WireFormat.ofUInt16, WireFormat.toUInt16]

public
instance: IsRightInverse WireFormat.toUInt16 WireFormat.ofUInt16 where
  right_inv x := by cases x <;> grind [WireFormat.ofUInt16, WireFormat.toUInt16]

public
def WireFormat.mf: NonExtensibleMessageFormat Bytes WireFormat :=
  .isomorphic .uint16BE WireFormat.ofUInt16 WireFormat.toUInt16
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem WireFormat.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: WireFormat):
  (WireFormat.mf (Bytes := Bytes)).Wf pred x = True
:= by
  simp [WireFormat.mf]

/--
enum {
    reserved(0),
    application(1),
    proposal(2),
    commit(3),
    (255)
} ContentType;
-/
public
inductive ContentType where
  | application
  | proposal
  | commit
deriving DecidableEq

public
def ContentType.ofUInt8 (n: UInt8): Option ContentType :=
  match n with
  | 1 => some .application
  | 2 => some .proposal
  | 3 => some .commit
  | _ => none

public
def ContentType.toUInt8: ContentType → UInt8
  | .application => 1
  | .proposal => 2
  | .commit => 3

public
instance: IsPartialLeftInverse ContentType.toUInt8 ContentType.ofUInt8 where
  left_inv n := by grind [ContentType.ofUInt8, ContentType.toUInt8]

public
instance: IsPartialRightInverse ContentType.toUInt8 ContentType.ofUInt8 where
  right_inv x := by cases x <;> rfl

public
def ContentType.mf: NonExtensibleMessageFormat Bytes ContentType :=
  .partiallyIsomorphic .uint8 ContentType.ofUInt8 ContentType.toUInt8
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem ContentType.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: ContentType):
  (ContentType.mf (Bytes := Bytes)).Wf pred x = True
:= by
  simp [ContentType.mf]

/-! ## FramedContent -/

/--
struct {
    opaque group_id<V>;
    uint64 epoch;
    Sender sender;
    opaque authenticated_data<V>;

    ContentType content_type;
    select (FramedContent.content_type) {
        case application:
          opaque application_data<V>;
        case proposal:
          Proposal proposal;
        case commit:
          Commit commit;
    };
} FramedContent;
-/
@[expose]
public
def MlsUntaggedContent (Bytes: Type) [BytesLike Bytes]: ContentType → Type
  | .application => MlsBytes Bytes
  | .proposal => Proposal Bytes
  | .commit => Commit Bytes

public
def MlsUntaggedContent.mf: (contentType: ContentType) → NonExtensibleMessageFormat Bytes (MlsUntaggedContent Bytes contentType)
  | .application => MlsBytes.mf
  | .proposal => Proposal.mf
  | .commit => Commit.mf

public
instance: ∀ contentType, (MlsUntaggedContent.mf (Bytes := Bytes) contentType).IsUnambiguous
  | .application | .proposal | .commit => by
    dsimp only [MlsUntaggedContent.mf, MlsUntaggedContent]
    infer_instance

public
instance: ∀ contentType, (MlsUntaggedContent.mf (Bytes := Bytes) contentType).HasUniqueRepresentation
  | .application | .proposal | .commit => by
    dsimp only [MlsUntaggedContent.mf, MlsUntaggedContent]
    infer_instance

public
instance: ∀ contentType, (MlsUntaggedContent.mf (Bytes := Bytes) contentType).IsConsuming
  | .application | .proposal | .commit => by
    dsimp only [MlsUntaggedContent.mf, MlsUntaggedContent]
    infer_instance

@[simp]
public
theorem MlsUntaggedContent.mf.wf_application (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: MlsUntaggedContent Bytes .application):
  (MlsUntaggedContent.mf .application).Wf pred x = pred x.val
:=
  MlsBytes.mf.wf_eq pred x

@[simp]
public
theorem MlsUntaggedContent.mf.wf_proposal (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: MlsUntaggedContent Bytes .proposal):
  (MlsUntaggedContent.mf .proposal).Wf pred x = Proposal.mf.Wf pred x
:= by
  simp [MlsUntaggedContent.mf, MlsUntaggedContent]

@[simp]
public
theorem MlsUntaggedContent.mf.wf_commit (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: MlsUntaggedContent Bytes .commit):
  (MlsUntaggedContent.mf .commit).Wf pred x = Commit.mf.Wf pred x
:= by
  simp [MlsUntaggedContent.mf, MlsUntaggedContent]

public
structure MlsTaggedContent (Bytes: Type) [BytesLike Bytes] where
  contentType: ContentType
  content: MlsUntaggedContent Bytes contentType

public
def MlsTaggedContent.f: (contentType: ContentType) × MlsUntaggedContent Bytes contentType → MlsTaggedContent Bytes :=
  fun ⟨contentType, content⟩ => { contentType, content }

public
def MlsTaggedContent.g: MlsTaggedContent Bytes → (contentType: ContentType) × MlsUntaggedContent Bytes contentType :=
  fun { contentType, content } => ⟨contentType, content⟩

public
instance: IsLeftInverse (MlsTaggedContent.g (Bytes := Bytes)) MlsTaggedContent.f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (MlsTaggedContent.g (Bytes := Bytes)) MlsTaggedContent.f := ⟨by intro _; rfl⟩

public
def MlsTaggedContent.mf: NonExtensibleMessageFormat Bytes (MlsTaggedContent Bytes) :=
  .isomorphic (.sigma ContentType.mf MlsUntaggedContent.mf) MlsTaggedContent.f MlsTaggedContent.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem MlsTaggedContent.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: MlsTaggedContent Bytes):
  (MlsTaggedContent.mf (Bytes := Bytes)).Wf pred x = (MlsUntaggedContent.mf x.contentType).Wf pred x.content
:= by
  simp [MlsTaggedContent.mf, MlsTaggedContent.g]

public
structure FramedContent (Bytes: Type) [BytesLike Bytes] where
  groupId: MlsBytes Bytes
  epoch: UInt64
  sender: Sender
  authenticatedData: MlsBytes Bytes
  content: MlsTaggedContent Bytes

namespace FramedContent

public
abbrev Raw (Bytes: Type) [BytesLike Bytes] :=
  MlsBytes Bytes × UInt64 × Sender × MlsBytes Bytes × MlsTaggedContent Bytes

public
def f: Raw Bytes → FramedContent Bytes :=
  fun (groupId, epoch, sender, authenticatedData, content) => { groupId, epoch, sender, authenticatedData, content }

public
def g: FramedContent Bytes → Raw Bytes :=
  fun { groupId, epoch, sender, authenticatedData, content } => (groupId, epoch, sender, authenticatedData, content)

public
instance: IsLeftInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩

end FramedContent

public
def FramedContent.mf: NonExtensibleMessageFormat Bytes (FramedContent Bytes) :=
  .isomorphic
    (.prod MlsBytes.mf (.prod .uint64BE (.prod Sender.mf (.prod MlsBytes.mf MlsTaggedContent.mf))))
    FramedContent.f FramedContent.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem FramedContent.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: FramedContent Bytes):
  (FramedContent.mf (Bytes := Bytes)).Wf pred x = (
    pred x.groupId.val ∧ pred x.authenticatedData.val ∧ MlsTaggedContent.mf.Wf pred x.content
  )
:= by
  simp [FramedContent.mf, FramedContent.g]

/-! ## FramedContentTBS -/

/--
Port of `knows_group_context` (from `MLS.TreeDEM.Message.Framing`).
Whether the `FramedContentTBS` contains the group context.
-/
public
def Sender.hasGroupContext: Sender → Bool
  | .member .. | .newMemberCommit => true
  | .external .. | .newMemberProposal => false

/--
struct {
    ProtocolVersion version = mls10;
    WireFormat wire_format;
    FramedContent content;
    select (FramedContentTBS.content.sender.sender_type) {
        case member:
        case new_member_commit:
            GroupContext context;
        case external:
        case new_member_proposal:
            struct{};
    };
} FramedContentTBS;
-/
public
structure FramedContentTBS (Bytes: Type) [BytesLike Bytes] where
  version: ProtocolVersion
  wireFormat: WireFormat
  content: FramedContent Bytes
  groupContext: StaticOption content.sender.hasGroupContext (GroupContext Bytes)

namespace FramedContentTBS

public
abbrev Raw (Bytes: Type) [BytesLike Bytes] :=
  ProtocolVersion × WireFormat ×
  ((content: FramedContent Bytes) × StaticOption content.sender.hasGroupContext (GroupContext Bytes))

public
def f: Raw Bytes → FramedContentTBS Bytes :=
  fun (version, wireFormat, ⟨content, groupContext⟩) => { version, wireFormat, content, groupContext }

public
def g: FramedContentTBS Bytes → Raw Bytes :=
  fun { version, wireFormat, content, groupContext } => (version, wireFormat, ⟨content, groupContext⟩)

public
instance: IsLeftInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩

end FramedContentTBS

public
def FramedContentTBS.mf: NonExtensibleMessageFormat Bytes (FramedContentTBS Bytes) :=
  .isomorphic
    (.prod ProtocolVersion.mf (.prod WireFormat.mf
      (.sigma FramedContent.mf (fun content => StaticOption.mf content.sender.hasGroupContext GroupContext.mf))))
    FramedContentTBS.f FramedContentTBS.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem FramedContentTBS.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: FramedContentTBS Bytes):
  (FramedContentTBS.mf (Bytes := Bytes)).Wf pred x = (
    FramedContent.mf.Wf pred x.content ∧ ∀ h, GroupContext.mf.Wf pred (x.groupContext.get h)
  )
:= by
  simp [FramedContentTBS.mf, FramedContentTBS.g]

/-! ## FramedContentAuthData -/

/--
struct {
    /* SignWithLabel(., "FramedContentTBS", FramedContentTBS) */
    opaque signature<V>;
    select (FramedContent.content_type) {
        case commit:
            /*
              MAC(confirmation_key,
                  GroupContext.confirmed_transcript_hash)
            */
            MAC confirmation_tag;
        case application:
        case proposal:
            struct{};
    };
} FramedContentAuthData;
-/
public
structure FramedContentAuthData (Bytes: Type) [BytesLike Bytes] (contentType: ContentType) where
  signature: MlsBytes Bytes
  confirmationTag: StaticOption (contentType == .commit) (Mac Bytes)

namespace FramedContentAuthData

variable {contentType: ContentType}

public
def f: MlsBytes Bytes × StaticOption (contentType == .commit) (Mac Bytes) → FramedContentAuthData Bytes contentType :=
  fun (signature, confirmationTag) => { signature, confirmationTag }

public
def g: FramedContentAuthData Bytes contentType → MlsBytes Bytes × StaticOption (contentType == .commit) (Mac Bytes) :=
  fun { signature, confirmationTag } => (signature, confirmationTag)

public
instance: IsLeftInverse (g (Bytes := Bytes) (contentType := contentType)) f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (g (Bytes := Bytes) (contentType := contentType)) f := ⟨by intro _; rfl⟩

end FramedContentAuthData

public
def FramedContentAuthData.mf (contentType: ContentType): NonExtensibleMessageFormat Bytes (FramedContentAuthData Bytes contentType) :=
  .isomorphic (.prod MlsBytes.mf (StaticOption.mf (contentType == .commit) Mac.mf)) FramedContentAuthData.f FramedContentAuthData.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem FramedContentAuthData.mf.wf_eq (contentType: ContentType) (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: FramedContentAuthData Bytes contentType):
  (FramedContentAuthData.mf contentType).Wf pred x = (
    pred x.signature.val ∧ ∀ h, pred (x.confirmationTag.get h).val
  )
:= by
  simp [FramedContentAuthData.mf, FramedContentAuthData.g]

/-! ## AuthenticatedContent -/

/--
struct {
    WireFormat wire_format;
    FramedContent content;
    FramedContentAuthData auth;
} AuthenticatedContent;
-/
public
structure AuthenticatedContent (Bytes: Type) [BytesLike Bytes] where
  wireFormat: WireFormat
  content: FramedContent Bytes
  auth: FramedContentAuthData Bytes content.content.contentType

namespace AuthenticatedContent

public
abbrev Raw (Bytes: Type) [BytesLike Bytes] :=
  WireFormat × ((content: FramedContent Bytes) × FramedContentAuthData Bytes content.content.contentType)

public
def f: Raw Bytes → AuthenticatedContent Bytes :=
  fun (wireFormat, ⟨content, auth⟩) => { wireFormat, content, auth }

public
def g: AuthenticatedContent Bytes → Raw Bytes :=
  fun { wireFormat, content, auth } => (wireFormat, ⟨content, auth⟩)

public
instance: IsLeftInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩

end AuthenticatedContent

public
def AuthenticatedContent.mf: NonExtensibleMessageFormat Bytes (AuthenticatedContent Bytes) :=
  .isomorphic
    (.prod WireFormat.mf (.sigma FramedContent.mf (fun content => FramedContentAuthData.mf content.content.contentType)))
    AuthenticatedContent.f AuthenticatedContent.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem AuthenticatedContent.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: AuthenticatedContent Bytes):
  (AuthenticatedContent.mf (Bytes := Bytes)).Wf pred x = (
    FramedContent.mf.Wf pred x.content ∧ (FramedContentAuthData.mf x.content.content.contentType).Wf pred x.auth
  )
:= by
  simp [AuthenticatedContent.mf, AuthenticatedContent.g]

/--
struct {
  FramedContentTBS content_tbs;
  FramedContentAuthData auth;
} AuthenticatedContentTBM;
-/
public
structure AuthenticatedContentTBM (Bytes: Type) [BytesLike Bytes] where
  contentTbs: FramedContentTBS Bytes
  auth: FramedContentAuthData Bytes contentTbs.content.content.contentType

namespace AuthenticatedContentTBM

public
abbrev Raw (Bytes: Type) [BytesLike Bytes] :=
  (contentTbs: FramedContentTBS Bytes) × FramedContentAuthData Bytes contentTbs.content.content.contentType

public
def f: Raw Bytes → AuthenticatedContentTBM Bytes :=
  fun ⟨contentTbs, auth⟩ => { contentTbs, auth }

public
def g: AuthenticatedContentTBM Bytes → Raw Bytes :=
  fun { contentTbs, auth } => ⟨contentTbs, auth⟩

public
instance: IsLeftInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩

end AuthenticatedContentTBM

public
def AuthenticatedContentTBM.mf: NonExtensibleMessageFormat Bytes (AuthenticatedContentTBM Bytes) :=
  .isomorphic
    (.sigma FramedContentTBS.mf (fun contentTbs => FramedContentAuthData.mf contentTbs.content.content.contentType))
    AuthenticatedContentTBM.f AuthenticatedContentTBM.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem AuthenticatedContentTBM.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: AuthenticatedContentTBM Bytes):
  (AuthenticatedContentTBM.mf (Bytes := Bytes)).Wf pred x = (
    FramedContentTBS.mf.Wf pred x.contentTbs ∧
    (FramedContentAuthData.mf x.contentTbs.content.content.contentType).Wf pred x.auth
  )
:= by
  simp [AuthenticatedContentTBM.mf, AuthenticatedContentTBM.g]

/-! ## PublicMessage -/

/-- Whether the `PublicMessage` contains a membership tag. -/
public
def Sender.isMember: Sender → Bool
  | .member .. => true
  | _ => false

/--
struct {
    FramedContent content;
    FramedContentAuthData auth;
    select (PublicMessage.content.sender.sender_type) {
        case member:
            MAC membership_tag;
        case external:
        case new_member_commit:
        case new_member_proposal:
            struct{};
    };
} PublicMessage;
-/
public
structure PublicMessage (Bytes: Type) [BytesLike Bytes] where
  content: FramedContent Bytes
  auth: FramedContentAuthData Bytes content.content.contentType
  membershipTag: StaticOption content.sender.isMember (Mac Bytes)

namespace PublicMessage

public
abbrev Raw (Bytes: Type) [BytesLike Bytes] :=
  (content: FramedContent Bytes) ×
    (FramedContentAuthData Bytes content.content.contentType × StaticOption content.sender.isMember (Mac Bytes))

public
def f: Raw Bytes → PublicMessage Bytes :=
  fun ⟨content, auth, membershipTag⟩ => { content, auth, membershipTag }

public
def g: PublicMessage Bytes → Raw Bytes :=
  fun { content, auth, membershipTag } => ⟨content, auth, membershipTag⟩

public
instance: IsLeftInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩

end PublicMessage

public
def PublicMessage.mf: NonExtensibleMessageFormat Bytes (PublicMessage Bytes) :=
  .isomorphic
    (.sigma FramedContent.mf (fun content =>
      .prod (FramedContentAuthData.mf content.content.contentType) (StaticOption.mf content.sender.isMember Mac.mf)))
    PublicMessage.f PublicMessage.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem PublicMessage.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: PublicMessage Bytes):
  (PublicMessage.mf (Bytes := Bytes)).Wf pred x = (
    FramedContent.mf.Wf pred x.content ∧ (FramedContentAuthData.mf x.content.content.contentType).Wf pred x.auth ∧
    ∀ h, pred (x.membershipTag.get h).val
  )
:= by
  simp [PublicMessage.mf, PublicMessage.g]

/-! ## PrivateMessage -/

/--
struct {
    opaque group_id<V>;
    uint64 epoch;
    ContentType content_type;
    opaque authenticated_data<V>;
    opaque encrypted_sender_data<V>;
    opaque ciphertext<V>;
} PrivateMessage;
-/
public
structure PrivateMessage (Bytes: Type) [BytesLike Bytes] where
  groupId: MlsBytes Bytes
  epoch: UInt64
  contentType: ContentType
  authenticatedData: MlsBytes Bytes
  encryptedSenderData: MlsBytes Bytes
  ciphertext: MlsBytes Bytes

namespace PrivateMessage

public
abbrev Raw (Bytes: Type) [BytesLike Bytes] :=
  MlsBytes Bytes × UInt64 × ContentType × MlsBytes Bytes × MlsBytes Bytes × MlsBytes Bytes

public
def f: Raw Bytes → PrivateMessage Bytes :=
  fun (groupId, epoch, contentType, authenticatedData, encryptedSenderData, ciphertext) =>
    { groupId, epoch, contentType, authenticatedData, encryptedSenderData, ciphertext }

public
def g: PrivateMessage Bytes → Raw Bytes :=
  fun { groupId, epoch, contentType, authenticatedData, encryptedSenderData, ciphertext } =>
    (groupId, epoch, contentType, authenticatedData, encryptedSenderData, ciphertext)

public
instance: IsLeftInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩

end PrivateMessage

public
def PrivateMessage.mf: NonExtensibleMessageFormat Bytes (PrivateMessage Bytes) :=
  .isomorphic
    (.prod MlsBytes.mf (.prod .uint64BE (.prod ContentType.mf (.prod MlsBytes.mf (.prod MlsBytes.mf MlsBytes.mf)))))
    PrivateMessage.f PrivateMessage.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem PrivateMessage.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: PrivateMessage Bytes):
  (PrivateMessage.mf (Bytes := Bytes)).Wf pred x = (
    pred x.groupId.val ∧ pred x.authenticatedData.val ∧ pred x.encryptedSenderData.val ∧ pred x.ciphertext.val
  )
:= by
  simp [PrivateMessage.mf, PrivateMessage.g]

/-! ## PrivateMessageContent -/

/--
struct {
    select (PrivateMessage.content_type) {
        case application:
          opaque application_data<V>;

        case proposal:
          Proposal proposal;

        case commit:
          Commit commit;
    };

    FramedContentAuthData auth;
    opaque padding[length_of_padding];
} PrivateMessageContent;
-/
public
structure PrivateMessageContentData (Bytes: Type) [BytesLike Bytes] (contentType: ContentType) where
  content: MlsUntaggedContent Bytes contentType
  auth: FramedContentAuthData Bytes contentType

namespace PrivateMessageContentData

variable {contentType: ContentType}

public
def f: MlsUntaggedContent Bytes contentType × FramedContentAuthData Bytes contentType → PrivateMessageContentData Bytes contentType :=
  fun (content, auth) => { content, auth }

public
def g: PrivateMessageContentData Bytes contentType → MlsUntaggedContent Bytes contentType × FramedContentAuthData Bytes contentType :=
  fun { content, auth } => (content, auth)

public
instance: IsLeftInverse (g (Bytes := Bytes) (contentType := contentType)) f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (g (Bytes := Bytes) (contentType := contentType)) f := ⟨by intro _; rfl⟩

end PrivateMessageContentData

public
def PrivateMessageContentData.mf (contentType: ContentType): NonExtensibleMessageFormat Bytes (PrivateMessageContentData Bytes contentType) :=
  .isomorphic (.prod (MlsUntaggedContent.mf contentType) (FramedContentAuthData.mf contentType))
    PrivateMessageContentData.f PrivateMessageContentData.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem PrivateMessageContentData.mf.wf_eq (contentType: ContentType) (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: PrivateMessageContentData Bytes contentType):
  (PrivateMessageContentData.mf contentType).Wf pred x = (
    (MlsUntaggedContent.mf contentType).Wf pred x.content ∧ (FramedContentAuthData.mf contentType).Wf pred x.auth
  )
:= by
  simp [PrivateMessageContentData.mf, PrivateMessageContentData.g]

public
abbrev ZeroByte := {x: UInt8 // x = 0}

public
def ZeroByte.mf: NonExtensibleMessageFormat Bytes ZeroByte :=
  .subtype .uint8 (fun x => x = 0)
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem ZeroByte.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: ZeroByte):
  (ZeroByte.mf (Bytes := Bytes)).Wf pred x = True
:= by
  simp [ZeroByte.mf]

public
structure PrivateMessageContent (Bytes: Type) [BytesLike Bytes] (contentType: ContentType) where
  data: PrivateMessageContentData Bytes contentType
  padding: List ZeroByte

namespace PrivateMessageContent

variable {contentType: ContentType}

public
def f: PrivateMessageContentData Bytes contentType × List ZeroByte → PrivateMessageContent Bytes contentType :=
  fun (data, padding) => { data, padding }

public
def g: PrivateMessageContent Bytes contentType → PrivateMessageContentData Bytes contentType × List ZeroByte :=
  fun { data, padding } => (data, padding)

public
instance: IsLeftInverse (g (Bytes := Bytes) (contentType := contentType)) f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (g (Bytes := Bytes) (contentType := contentType)) f := ⟨by intro _; rfl⟩

end PrivateMessageContent

/-- Port of `pse_private_message_content_nt`: the padding extends until the end of the buffer. -/
public
def PrivateMessageContent.mf (contentType: ContentType): ExtensibleMessageFormat Bytes (PrivateMessageContent Bytes contentType) :=
  .isomorphic (.prod (PrivateMessageContentData.mf contentType) (.list ZeroByte.mf))
    PrivateMessageContent.f PrivateMessageContent.g
deriving ExtensibleMessageFormat.IsUnambiguous, ExtensibleMessageFormat.HasUniqueRepresentation

@[simp]
public
theorem PrivateMessageContent.mf.wf_eq (contentType: ContentType) (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: PrivateMessageContent Bytes contentType):
  (PrivateMessageContent.mf contentType).Wf pred x = (PrivateMessageContentData.mf contentType).Wf pred x.data
:= by
  simp [PrivateMessageContent.mf, PrivateMessageContent.g]

/--
struct {
    opaque group_id<V>;
    uint64 epoch;
    ContentType content_type;
    opaque authenticated_data<V>;
} PrivateContentAAD;
-/
public
structure PrivateContentAAD (Bytes: Type) [BytesLike Bytes] where
  groupId: MlsBytes Bytes
  epoch: UInt64
  contentType: ContentType
  authenticatedData: MlsBytes Bytes

namespace PrivateContentAAD

public
abbrev Raw (Bytes: Type) [BytesLike Bytes] :=
  MlsBytes Bytes × UInt64 × ContentType × MlsBytes Bytes

public
def f: Raw Bytes → PrivateContentAAD Bytes :=
  fun (groupId, epoch, contentType, authenticatedData) => { groupId, epoch, contentType, authenticatedData }

public
def g: PrivateContentAAD Bytes → Raw Bytes :=
  fun { groupId, epoch, contentType, authenticatedData } => (groupId, epoch, contentType, authenticatedData)

public
instance: IsLeftInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩

end PrivateContentAAD

public
def PrivateContentAAD.mf: NonExtensibleMessageFormat Bytes (PrivateContentAAD Bytes) :=
  .isomorphic (.prod MlsBytes.mf (.prod .uint64BE (.prod ContentType.mf MlsBytes.mf)))
    PrivateContentAAD.f PrivateContentAAD.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem PrivateContentAAD.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: PrivateContentAAD Bytes):
  (PrivateContentAAD.mf (Bytes := Bytes)).Wf pred x = (
    pred x.groupId.val ∧ pred x.authenticatedData.val
  )
:= by
  simp [PrivateContentAAD.mf, PrivateContentAAD.g]

/--
struct {
    uint32 leaf_index;
    uint32 generation;
    opaque reuse_guard[4];
} SenderData;
-/
public
structure SenderData (Bytes: Type) [BytesLike Bytes] where
  leafIndex: UInt32
  generation: UInt32
  reuseGuard: {b: Bytes // BytesLike.length b = 4}

namespace SenderData

public
abbrev Raw (Bytes: Type) [BytesLike Bytes] :=
  UInt32 × UInt32 × {b: Bytes // BytesLike.length b = 4}

public
def f: Raw Bytes → SenderData Bytes :=
  fun (leafIndex, generation, reuseGuard) => { leafIndex, generation, reuseGuard }

public
def g: SenderData Bytes → Raw Bytes :=
  fun { leafIndex, generation, reuseGuard } => (leafIndex, generation, reuseGuard)

public
instance: IsLeftInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩

end SenderData

public
def SenderData.mf: NonExtensibleMessageFormat Bytes (SenderData Bytes) :=
  .isomorphic (.prod .uint32BE (.prod .uint32BE (.fixedLengthBytes 4))) SenderData.f SenderData.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem SenderData.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: SenderData Bytes):
  (SenderData.mf (Bytes := Bytes)).Wf pred x = pred x.reuseGuard.val
:= by
  simp [SenderData.mf, SenderData.g]

/--
struct {
    opaque group_id<V>;
    uint64 epoch;
    ContentType content_type;
} SenderDataAAD;
-/
public
structure SenderDataAAD (Bytes: Type) [BytesLike Bytes] where
  groupId: MlsBytes Bytes
  epoch: UInt64
  contentType: ContentType

namespace SenderDataAAD

public
abbrev Raw (Bytes: Type) [BytesLike Bytes] :=
  MlsBytes Bytes × UInt64 × ContentType

public
def f: Raw Bytes → SenderDataAAD Bytes :=
  fun (groupId, epoch, contentType) => { groupId, epoch, contentType }

public
def g: SenderDataAAD Bytes → Raw Bytes :=
  fun { groupId, epoch, contentType } => (groupId, epoch, contentType)

public
instance: IsLeftInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩

end SenderDataAAD

public
def SenderDataAAD.mf: NonExtensibleMessageFormat Bytes (SenderDataAAD Bytes) :=
  .isomorphic (.prod MlsBytes.mf (.prod .uint64BE ContentType.mf)) SenderDataAAD.f SenderDataAAD.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem SenderDataAAD.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: SenderDataAAD Bytes):
  (SenderDataAAD.mf (Bytes := Bytes)).Wf pred x = pred x.groupId.val
:= by
  simp [SenderDataAAD.mf, SenderDataAAD.g]

/-! ## Transcript hashes -/

/--
struct {
    WireFormat wire_format;
    FramedContent content; /* with content_type == commit */
    opaque signature<V>;
} ConfirmedTranscriptHashInput;
-/
public
structure ConfirmedTranscriptHashInput (Bytes: Type) [BytesLike Bytes] where
  wireFormat: WireFormat
  content: FramedContent Bytes
  signature: MlsBytes Bytes

namespace ConfirmedTranscriptHashInput

public
abbrev Raw (Bytes: Type) [BytesLike Bytes] :=
  WireFormat × FramedContent Bytes × MlsBytes Bytes

public
def f: Raw Bytes → ConfirmedTranscriptHashInput Bytes :=
  fun (wireFormat, content, signature) => { wireFormat, content, signature }

public
def g: ConfirmedTranscriptHashInput Bytes → Raw Bytes :=
  fun { wireFormat, content, signature } => (wireFormat, content, signature)

public
instance: IsLeftInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩

end ConfirmedTranscriptHashInput

public
def ConfirmedTranscriptHashInput.mf: NonExtensibleMessageFormat Bytes (ConfirmedTranscriptHashInput Bytes) :=
  .isomorphic (.prod WireFormat.mf (.prod FramedContent.mf MlsBytes.mf))
    ConfirmedTranscriptHashInput.f ConfirmedTranscriptHashInput.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem ConfirmedTranscriptHashInput.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: ConfirmedTranscriptHashInput Bytes):
  (ConfirmedTranscriptHashInput.mf (Bytes := Bytes)).Wf pred x = (
    FramedContent.mf.Wf pred x.content ∧ pred x.signature.val
  )
:= by
  simp [ConfirmedTranscriptHashInput.mf, ConfirmedTranscriptHashInput.g]

/--
struct {
    MAC confirmation_tag;
} InterimTranscriptHashInput;
-/
public
structure InterimTranscriptHashInput (Bytes: Type) [BytesLike Bytes] where
  confirmationTag: Mac Bytes

public
instance: IsLeftInverse (InterimTranscriptHashInput.confirmationTag (Bytes := Bytes)) InterimTranscriptHashInput.mk := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (InterimTranscriptHashInput.confirmationTag (Bytes := Bytes)) InterimTranscriptHashInput.mk := ⟨by intro _; rfl⟩

public
def InterimTranscriptHashInput.mf: NonExtensibleMessageFormat Bytes (InterimTranscriptHashInput Bytes) :=
  .isomorphic Mac.mf InterimTranscriptHashInput.mk InterimTranscriptHashInput.confirmationTag
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem InterimTranscriptHashInput.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: InterimTranscriptHashInput Bytes):
  (InterimTranscriptHashInput.mf (Bytes := Bytes)).Wf pred x = pred x.confirmationTag.val
:= by
  simp [InterimTranscriptHashInput.mf]

/-! ## MLSMessage -/

/--
struct {
    ProtocolVersion version = mls10;
    WireFormat wire_format;
    select (MLSMessage.wire_format) {
        case mls_public_message:
            PublicMessage public_message;
        case mls_private_message:
            PrivateMessage private_message;
        case mls_welcome:
            Welcome welcome;
        case mls_group_info:
            GroupInfo group_info;
        case mls_key_package:
            KeyPackage key_package;
    };
} MLSMessage;
-/
public
inductive Mls10Message (Bytes: Type) [BytesLike Bytes] where
  | publicMessage: PublicMessage Bytes → Mls10Message Bytes
  | privateMessage: PrivateMessage Bytes → Mls10Message Bytes
  | welcome: Welcome Bytes → Mls10Message Bytes
  | groupInfo: GroupInfo Bytes → Mls10Message Bytes
  | keyPackage: KeyPackage Bytes tkt → Mls10Message Bytes

namespace Mls10Message

@[expose]
public
def internalType (Bytes: Type) [BytesLike Bytes]: WireFormat → Type
  | .mlsPublicMessage => PublicMessage Bytes
  | .mlsPrivateMessage => PrivateMessage Bytes
  | .mlsWelcome => Welcome Bytes
  | .mlsGroupInfo => GroupInfo Bytes
  | .mlsKeyPackage => KeyPackage Bytes tkt
  | .reserved | .unknown .. => Empty

@[expose]
public
def internalType.mf: (t: WireFormat) → NonExtensibleMessageFormat Bytes (internalType Bytes t)
  | .mlsPublicMessage => PublicMessage.mf
  | .mlsPrivateMessage => PrivateMessage.mf
  | .mlsWelcome => Welcome.mf
  | .mlsGroupInfo => GroupInfo.mf
  | .mlsKeyPackage => KeyPackage.mf tkt
  | .reserved | .unknown .. => .empty

public
instance: ∀ t, (internalType.mf (Bytes := Bytes) t).IsUnambiguous
  | .mlsPublicMessage | .mlsPrivateMessage | .mlsWelcome | .mlsGroupInfo | .mlsKeyPackage
  | .reserved | .unknown .. => by
    dsimp only [internalType.mf, internalType]
    infer_instance

public
instance: ∀ t, (internalType.mf (Bytes := Bytes) t).HasUniqueRepresentation
  | .mlsPublicMessage | .mlsPrivateMessage | .mlsWelcome | .mlsGroupInfo | .mlsKeyPackage
  | .reserved | .unknown .. => by
    dsimp only [internalType.mf, internalType]
    infer_instance

public
def f: (t: WireFormat) × internalType Bytes t → Mls10Message Bytes
  | ⟨.mlsPublicMessage, x⟩ => .publicMessage x
  | ⟨.mlsPrivateMessage, x⟩ => .privateMessage x
  | ⟨.mlsWelcome, x⟩ => .welcome x
  | ⟨.mlsGroupInfo, x⟩ => .groupInfo x
  | ⟨.mlsKeyPackage, x⟩ => .keyPackage x
  | ⟨.reserved, x⟩ | ⟨.unknown .., x⟩ => nomatch x

public
def g: Mls10Message Bytes → (t: WireFormat) × internalType Bytes t
  | .publicMessage x => ⟨.mlsPublicMessage, x⟩
  | .privateMessage x => ⟨.mlsPrivateMessage, x⟩
  | .welcome x => ⟨.mlsWelcome, x⟩
  | .groupInfo x => ⟨.mlsGroupInfo, x⟩
  | .keyPackage x => ⟨.mlsKeyPackage, x⟩

public
instance: IsLeftInverse (g (Bytes := Bytes)) f := ⟨by
  intro ⟨t, x⟩; cases t <;> first | rfl | exact nomatch x⟩
public
instance: IsRightInverse (g (Bytes := Bytes)) f := ⟨by intro x; cases x <;> rfl⟩

end Mls10Message

public
def Mls10Message.mf: NonExtensibleMessageFormat Bytes (Mls10Message Bytes) :=
  .isomorphic (.sigma WireFormat.mf Mls10Message.internalType.mf) Mls10Message.f Mls10Message.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem Mls10Message.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: Mls10Message Bytes):
  (Mls10Message.mf (Bytes := Bytes)).Wf pred x = (
    match x with
    | .publicMessage m => PublicMessage.mf.Wf pred m
    | .privateMessage m => PrivateMessage.mf.Wf pred m
    | .welcome m => Welcome.mf.Wf pred m
    | .groupInfo m => GroupInfo.mf.Wf pred m
    | .keyPackage m => (KeyPackage.mf tkt).Wf pred m
  )
:= by
  cases x <;> simp [Mls10Message.mf, Mls10Message.g] <;> simp [Mls10Message.internalType.mf, Mls10Message.internalType]

public
inductive MlsMessage (Bytes: Type) [BytesLike Bytes] where
  | mls10: Mls10Message Bytes → MlsMessage Bytes

namespace MlsMessage

@[expose]
public
def internalType (Bytes: Type) [BytesLike Bytes]: ProtocolVersion → Type
  | .mls10 => Mls10Message Bytes
  | .reserved | .unknown .. => Empty

@[expose]
public
def internalType.mf: (t: ProtocolVersion) → NonExtensibleMessageFormat Bytes (internalType Bytes t)
  | .mls10 => Mls10Message.mf
  | .reserved | .unknown .. => .empty

public
instance: ∀ t, (internalType.mf (Bytes := Bytes) t).IsUnambiguous
  | .mls10 | .reserved | .unknown .. => by
    dsimp only [internalType.mf, internalType]
    infer_instance

public
instance: ∀ t, (internalType.mf (Bytes := Bytes) t).HasUniqueRepresentation
  | .mls10 | .reserved | .unknown .. => by
    dsimp only [internalType.mf, internalType]
    infer_instance

public
def f: (t: ProtocolVersion) × internalType Bytes t → MlsMessage Bytes
  | ⟨.mls10, x⟩ => .mls10 x
  | ⟨.reserved, x⟩ | ⟨.unknown .., x⟩ => nomatch x

public
def g: MlsMessage Bytes → (t: ProtocolVersion) × internalType Bytes t
  | .mls10 x => ⟨.mls10, x⟩

public
instance: IsLeftInverse (g (Bytes := Bytes)) f := ⟨by
  intro ⟨t, x⟩; cases t <;> first | rfl | exact nomatch x⟩
public
instance: IsRightInverse (g (Bytes := Bytes)) f := ⟨by intro x; cases x <;> rfl⟩

end MlsMessage

public
def MlsMessage.mf: NonExtensibleMessageFormat Bytes (MlsMessage Bytes) :=
  .isomorphic (.sigma ProtocolVersion.mf MlsMessage.internalType.mf) MlsMessage.f MlsMessage.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem MlsMessage.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: MlsMessage Bytes):
  (MlsMessage.mf (Bytes := Bytes)).Wf pred x = (
    match x with
    | .mls10 m => Mls10Message.mf.Wf pred m
  )
:= by
  cases x <;> simp [MlsMessage.mf, MlsMessage.g] <;> simp [MlsMessage.internalType.mf, MlsMessage.internalType]

end MLS.TreeDEM
