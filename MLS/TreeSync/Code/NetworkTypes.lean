module

public import MLS.Common.Code.NetworkTypes

/-!
Port of `MLS.TreeSync.NetworkTypes`.
-/

namespace MLS.TreeSync

open Comparse
open MLS

variable {Bytes: Type} [BytesLike Bytes]

/--
Port of `treekem_types`.
The `hasEq` requirements of the F* version are dropped,
and we additionally require the formats to be non-ambiguous, have unique representation, and consume their input.
-/
public
structure TreeKEMTypes (Bytes: Type) [BytesLike Bytes] where
  LeafContent: Type
  NodeContent: Type
  mfLeafContent: NonExtensibleMessageFormat Bytes LeafContent
  mfNodeContent: NonExtensibleMessageFormat Bytes NodeContent
  [mfLeafContent_na: mfLeafContent.IsUnambiguous]
  [mfLeafContent_ur: mfLeafContent.HasUniqueRepresentation]
  [mfLeafContent_pc: mfLeafContent.IsConsuming]
  [mfNodeContent_na: mfNodeContent.IsUnambiguous]
  [mfNodeContent_ur: mfNodeContent.HasUniqueRepresentation]
  [mfNodeContent_pc: mfNodeContent.IsConsuming]

attribute [instance] TreeKEMTypes.mfLeafContent_na TreeKEMTypes.mfLeafContent_ur TreeKEMTypes.mfLeafContent_pc
attribute [instance] TreeKEMTypes.mfNodeContent_na TreeKEMTypes.mfNodeContent_ur TreeKEMTypes.mfNodeContent_pc

/-! ## LeafNodeSource -/

/--
enum {
    reserved(0),
    key_package(1),
    update(2),
    commit(3),
    (255)
} LeafNodeSource;
-/
public
inductive LeafNodeSource where
  | keyPackage
  | update
  | commit
deriving DecidableEq

public
def LeafNodeSource.ofUInt8 (n: UInt8): Option LeafNodeSource :=
  match n with
  | 1 => some .keyPackage
  | 2 => some .update
  | 3 => some .commit
  | _ => none

public
def LeafNodeSource.toUInt8: LeafNodeSource → UInt8
  | .keyPackage => 1
  | .update => 2
  | .commit => 3

public
instance: IsPartialLeftInverse LeafNodeSource.toUInt8 LeafNodeSource.ofUInt8 where
  left_inv n := by grind [LeafNodeSource.ofUInt8, LeafNodeSource.toUInt8]

public
instance: IsPartialRightInverse LeafNodeSource.toUInt8 LeafNodeSource.ofUInt8 where
  right_inv x := by cases x <;> rfl

public
def LeafNodeSource.mf: NonExtensibleMessageFormat Bytes LeafNodeSource :=
  .partiallyIsomorphic .uint8 LeafNodeSource.ofUInt8 LeafNodeSource.toUInt8
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem LeafNodeSource.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: LeafNodeSource):
  (LeafNodeSource.mf (Bytes := Bytes)).Wf pred x = True
:= by
  simp [LeafNodeSource.mf]

/-! ## Capabilities -/

/--
struct {
    ProtocolVersion versions<V>;
    CipherSuite ciphersuites<V>;
    ExtensionType extensions<V>;
    ProposalType proposals<V>;
    CredentialType credentials<V>;
} Capabilities;
-/
public
structure Capabilities (Bytes: Type) [BytesLike Bytes] where
  versions: MlsList (ProtocolVersion.mf (Bytes := Bytes))
  ciphersuites: MlsList (CipherSuite.mf (Bytes := Bytes))
  extensions: MlsList (ExtensionType.mf (Bytes := Bytes))
  proposals: MlsList (ProposalType.mf (Bytes := Bytes))
  credentials: MlsList (CredentialType.mf (Bytes := Bytes))

public
def Capabilities.f:
  MlsList (ProtocolVersion.mf (Bytes := Bytes)) × MlsList (CipherSuite.mf (Bytes := Bytes)) ×
  MlsList (ExtensionType.mf (Bytes := Bytes)) × MlsList (ProposalType.mf (Bytes := Bytes)) ×
  MlsList (CredentialType.mf (Bytes := Bytes))
  → Capabilities Bytes
:=
  fun (versions, ciphersuites, extensions, proposals, credentials) =>
    { versions, ciphersuites, extensions, proposals, credentials }

public
def Capabilities.g:
  Capabilities Bytes
  → MlsList (ProtocolVersion.mf (Bytes := Bytes)) × MlsList (CipherSuite.mf (Bytes := Bytes)) ×
    MlsList (ExtensionType.mf (Bytes := Bytes)) × MlsList (ProposalType.mf (Bytes := Bytes)) ×
    MlsList (CredentialType.mf (Bytes := Bytes))
:=
  fun { versions, ciphersuites, extensions, proposals, credentials } =>
    (versions, ciphersuites, extensions, proposals, credentials)

public
instance: IsLeftInverse (Capabilities.g (Bytes := Bytes)) Capabilities.f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (Capabilities.g (Bytes := Bytes)) Capabilities.f := ⟨by intro _; rfl⟩

public
def Capabilities.mf: NonExtensibleMessageFormat Bytes (Capabilities Bytes) :=
  .isomorphic
    (.prod (MlsList.mf ProtocolVersion.mf) (.prod (MlsList.mf CipherSuite.mf)
      (.prod (MlsList.mf ExtensionType.mf) (.prod (MlsList.mf ProposalType.mf) (MlsList.mf CredentialType.mf)))))
    Capabilities.f Capabilities.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem Capabilities.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: Capabilities Bytes):
  (Capabilities.mf (Bytes := Bytes)).Wf pred x = True
:= by
  simp [Capabilities.mf]

/-! ## Lifetime -/

/--
struct {
    uint64 not_before;
    uint64 not_after;
} Lifetime;
-/
public
structure Lifetime where
  notBefore: UInt64
  notAfter: UInt64

public
def Lifetime.f: UInt64 × UInt64 → Lifetime :=
  fun (notBefore, notAfter) => { notBefore, notAfter }

public
def Lifetime.g: Lifetime → UInt64 × UInt64 :=
  fun { notBefore, notAfter } => (notBefore, notAfter)

public
instance: IsLeftInverse Lifetime.g Lifetime.f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse Lifetime.g Lifetime.f := ⟨by intro _; rfl⟩

public
def Lifetime.mf: NonExtensibleMessageFormat Bytes Lifetime :=
  .isomorphic (.prod .uint64BE .uint64BE) Lifetime.f Lifetime.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem Lifetime.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: Lifetime):
  (Lifetime.mf (Bytes := Bytes)).Wf pred x = True
:= by
  simp [Lifetime.mf]

/-! ## LeafNode -/

/--
struct {
    HPKEPublicKey encryption_key;
    SignaturePublicKey signature_key;
    Credential credential;
    Capabilities capabilities;

    LeafNodeSource leaf_node_source;
    select (LeafNode.leaf_node_source) {
        case key_package:
            Lifetime lifetime;

        case update:
            struct{};

        case commit:
            opaque parent_hash<V>;
    }

    Extension extensions<V>;
    // SignWithLabel(., "LeafNodeTBS", LeafNodeTBS)
    opaque signature<V>;
} LeafNode;
-/
public
structure LeafNodeData (Bytes: Type) [BytesLike Bytes] (tkt: TreeKEMTypes Bytes) where
  /-- encryption key -/
  content: tkt.LeafContent
  signatureKey: SignaturePublicKey Bytes
  credential: Credential Bytes
  capabilities: Capabilities Bytes
  source: LeafNodeSource
  lifetime: StaticOption (source == .keyPackage) Lifetime
  parentHash: StaticOption (source == .commit) (MlsBytes Bytes)
  extensions: MlsList (Extension.mf (Bytes := Bytes))

namespace LeafNodeData

variable {tkt: TreeKEMTypes Bytes}

public
abbrev Raw (Bytes: Type) [BytesLike Bytes] (tkt: TreeKEMTypes Bytes) :=
  tkt.LeafContent × SignaturePublicKey Bytes × Credential Bytes × Capabilities Bytes ×
  ((source: LeafNodeSource) ×
    (StaticOption (source == .keyPackage) Lifetime × StaticOption (source == .commit) (MlsBytes Bytes) ×
     MlsList (Extension.mf (Bytes := Bytes))))

public
def f: Raw Bytes tkt → LeafNodeData Bytes tkt :=
  fun (content, signatureKey, credential, capabilities, ⟨source, lifetime, parentHash, extensions⟩) =>
    { content, signatureKey, credential, capabilities, source, lifetime, parentHash, extensions }

public
def g: LeafNodeData Bytes tkt → Raw Bytes tkt :=
  fun { content, signatureKey, credential, capabilities, source, lifetime, parentHash, extensions } =>
    (content, signatureKey, credential, capabilities, ⟨source, lifetime, parentHash, extensions⟩)

public
instance: IsLeftInverse (g (tkt := tkt)) f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (g (tkt := tkt)) f := ⟨by intro _; rfl⟩

end LeafNodeData

public
def LeafNodeData.mf (tkt: TreeKEMTypes Bytes): NonExtensibleMessageFormat Bytes (LeafNodeData Bytes tkt) :=
  .isomorphic
    (.prod tkt.mfLeafContent (.prod SignaturePublicKey.mf (.prod Credential.mf (.prod Capabilities.mf
      (.sigma LeafNodeSource.mf (fun source =>
        .prod (StaticOption.mf (source == .keyPackage) Lifetime.mf)
          (.prod (StaticOption.mf (source == .commit) MlsBytes.mf) (MlsList.mf Extension.mf))))))))
    LeafNodeData.f LeafNodeData.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem LeafNodeData.mf.wf_eq (tkt: TreeKEMTypes Bytes) (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: LeafNodeData Bytes tkt):
  (LeafNodeData.mf tkt).Wf pred x = (
    tkt.mfLeafContent.Wf pred x.content ∧ pred x.signatureKey.val ∧ Credential.mf.Wf pred x.credential ∧
    (∀ h, pred (x.parentHash.get h).val) ∧ ∀ e ∈ x.extensions.val, Extension.mf.Wf pred e
  )
:= by
  simp [LeafNodeData.mf, LeafNodeData.g]

public
structure LeafNode (Bytes: Type) [BytesLike Bytes] (tkt: TreeKEMTypes Bytes) where
  data: LeafNodeData Bytes tkt
  signature: MlsBytes Bytes

namespace LeafNode

variable {tkt: TreeKEMTypes Bytes}

public
def f: LeafNodeData Bytes tkt × MlsBytes Bytes → LeafNode Bytes tkt :=
  fun (data, signature) => { data, signature }

public
def g: LeafNode Bytes tkt → LeafNodeData Bytes tkt × MlsBytes Bytes :=
  fun { data, signature } => (data, signature)

public
instance: IsLeftInverse (g (tkt := tkt)) f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (g (tkt := tkt)) f := ⟨by intro _; rfl⟩

end LeafNode

@[expose]
public
def LeafNode.mf (tkt: TreeKEMTypes Bytes): NonExtensibleMessageFormat Bytes (LeafNode Bytes tkt) :=
  .isomorphic (.prod (LeafNodeData.mf tkt) MlsBytes.mf) LeafNode.f LeafNode.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem LeafNode.mf.wf_eq (tkt: TreeKEMTypes Bytes) (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: LeafNode Bytes tkt):
  (LeafNode.mf tkt).Wf pred x = (
    (LeafNodeData.mf tkt).Wf pred x.data ∧ pred x.signature.val
  )
:= by
  simp [LeafNode.mf, LeafNode.g]

/-! ## LeafNodeTBS -/

/--
struct {
    HPKEPublicKey encryption_key;
    SignaturePublicKey signature_key;
    Credential credential;
    Capabilities capabilities;

    LeafNodeSource leaf_node_source;
    select (LeafNodeTBS.leaf_node_source) {
        case key_package:
            Lifetime lifetime;

        case update:
            struct{};

        case commit:
            opaque parent_hash<V>;
    }

    Extension extensions<V>;

    select (LeafNodeTBS.leaf_node_source) {
        case key_package:
            struct{};

        case update:
            opaque group_id<V>;

        case commit:
            opaque group_id<V>;
    }
} LeafNodeTBS;
-/
public
structure LeafNodeTBS (Bytes: Type) [BytesLike Bytes] (tkt: TreeKEMTypes Bytes) where
  data: LeafNodeData Bytes tkt
  groupId: StaticOption (data.source == .update || data.source == .commit) (MlsBytes Bytes)
  leafIndex: StaticOption (data.source == .update || data.source == .commit) UInt32

namespace LeafNodeTBS

variable {tkt: TreeKEMTypes Bytes}

public
abbrev Raw (Bytes: Type) [BytesLike Bytes] (tkt: TreeKEMTypes Bytes) :=
  (data: LeafNodeData Bytes tkt) ×
    (StaticOption (data.source == .update || data.source == .commit) (MlsBytes Bytes) ×
     StaticOption (data.source == .update || data.source == .commit) UInt32)

public
def f: Raw Bytes tkt → LeafNodeTBS Bytes tkt :=
  fun ⟨data, groupId, leafIndex⟩ => { data, groupId, leafIndex }

public
def g: LeafNodeTBS Bytes tkt → Raw Bytes tkt :=
  fun { data, groupId, leafIndex } => ⟨data, groupId, leafIndex⟩

public
instance: IsLeftInverse (g (tkt := tkt)) f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (g (tkt := tkt)) f := ⟨by intro _; rfl⟩

end LeafNodeTBS

public
def LeafNodeTBS.mf (tkt: TreeKEMTypes Bytes): NonExtensibleMessageFormat Bytes (LeafNodeTBS Bytes tkt) :=
  .isomorphic
    (.sigma (LeafNodeData.mf tkt) (fun data =>
      .prod (StaticOption.mf (data.source == .update || data.source == .commit) MlsBytes.mf)
        (StaticOption.mf (data.source == .update || data.source == .commit) .uint32BE)))
    LeafNodeTBS.f LeafNodeTBS.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem LeafNodeTBS.mf.wf_eq (tkt: TreeKEMTypes Bytes) (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: LeafNodeTBS Bytes tkt):
  (LeafNodeTBS.mf tkt).Wf pred x = (
    (LeafNodeData.mf tkt).Wf pred x.data ∧ ∀ h, pred (x.groupId.get h).val
  )
:= by
  simp [LeafNodeTBS.mf, LeafNodeTBS.g]

/-! ## ParentNode -/

/--
struct {
    HPKEPublicKey encryption_key;
    opaque parent_hash<V>;
    uint32 unmerged_leaves<V>;
} ParentNode;
-/
public
structure ParentNode (Bytes: Type) [BytesLike Bytes] (tkt: TreeKEMTypes Bytes) where
  /-- encryption key -/
  content: tkt.NodeContent
  parentHash: MlsBytes Bytes
  unmergedLeaves: MlsList (NonExtensibleMessageFormat.uint32BE (Bytes := Bytes))

namespace ParentNode

variable {tkt: TreeKEMTypes Bytes}

public
def f: tkt.NodeContent × MlsBytes Bytes × MlsList (NonExtensibleMessageFormat.uint32BE (Bytes := Bytes)) → ParentNode Bytes tkt :=
  fun (content, parentHash, unmergedLeaves) => { content, parentHash, unmergedLeaves }

public
def g: ParentNode Bytes tkt → tkt.NodeContent × MlsBytes Bytes × MlsList (NonExtensibleMessageFormat.uint32BE (Bytes := Bytes)) :=
  fun { content, parentHash, unmergedLeaves } => (content, parentHash, unmergedLeaves)

public
instance: IsLeftInverse (g (tkt := tkt)) f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (g (tkt := tkt)) f := ⟨by intro _; rfl⟩

end ParentNode

public
def ParentNode.mf (tkt: TreeKEMTypes Bytes): NonExtensibleMessageFormat Bytes (ParentNode Bytes tkt) :=
  .isomorphic (.prod tkt.mfNodeContent (.prod MlsBytes.mf (MlsList.mf .uint32BE))) ParentNode.f ParentNode.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem ParentNode.mf.wf_eq (tkt: TreeKEMTypes Bytes) (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: ParentNode Bytes tkt):
  (ParentNode.mf tkt).Wf pred x = (
    tkt.mfNodeContent.Wf pred x.content ∧ pred x.parentHash.val
  )
:= by
  simp [ParentNode.mf, ParentNode.g]

/-! ## NodeType -/

/--
enum {
    reserved(0),
    leaf(1),
    parent(2),
    (255)
} NodeType;
-/
public
inductive NodeType where
  | leaf
  | parent
deriving DecidableEq

public
def NodeType.ofUInt8 (n: UInt8): Option NodeType :=
  match n with
  | 1 => some .leaf
  | 2 => some .parent
  | _ => none

public
def NodeType.toUInt8: NodeType → UInt8
  | .leaf => 1
  | .parent => 2

public
instance: IsPartialLeftInverse NodeType.toUInt8 NodeType.ofUInt8 where
  left_inv n := by grind [NodeType.ofUInt8, NodeType.toUInt8]

public
instance: IsPartialRightInverse NodeType.toUInt8 NodeType.ofUInt8 where
  right_inv x := by cases x <;> rfl

public
def NodeType.mf: NonExtensibleMessageFormat Bytes NodeType :=
  .partiallyIsomorphic .uint8 NodeType.ofUInt8 NodeType.toUInt8
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem NodeType.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: NodeType):
  (NodeType.mf (Bytes := Bytes)).Wf pred x = True
:= by
  simp [NodeType.mf]

/-! ## Node -/

/--
struct {
    NodeType node_type;
    select (Node.node_type) {
        case leaf:   LeafNode leaf_node;
        case parent: ParentNode parent_node;
    };
} Node;
-/
public
inductive Node (Bytes: Type) [BytesLike Bytes] (tkt: TreeKEMTypes Bytes) where
  | leaf: LeafNode Bytes tkt → Node Bytes tkt
  | parent: ParentNode Bytes tkt → Node Bytes tkt

namespace Node

variable {tkt: TreeKEMTypes Bytes}

@[expose]
public
def internalType (Bytes: Type) [BytesLike Bytes] (tkt: TreeKEMTypes Bytes): NodeType → Type
  | .leaf => LeafNode Bytes tkt
  | .parent => ParentNode Bytes tkt

@[expose]
public
def internalType.mf (tkt: TreeKEMTypes Bytes): (t: NodeType) → NonExtensibleMessageFormat Bytes (internalType Bytes tkt t)
  | .leaf => LeafNode.mf tkt
  | .parent => ParentNode.mf tkt

public
instance: ∀ t, (internalType.mf tkt t).IsUnambiguous
  | .leaf | .parent => by
    dsimp only [internalType.mf, internalType]
    infer_instance

public
instance: ∀ t, (internalType.mf tkt t).HasUniqueRepresentation
  | .leaf | .parent => by
    dsimp only [internalType.mf, internalType]
    infer_instance

public
def f: (t: NodeType) × internalType Bytes tkt t → Node Bytes tkt
  | ⟨.leaf, x⟩ => .leaf x
  | ⟨.parent, x⟩ => .parent x

public
def g: Node Bytes tkt → (t: NodeType) × internalType Bytes tkt t
  | .leaf x => ⟨.leaf, x⟩
  | .parent x => ⟨.parent, x⟩

public
instance: IsLeftInverse (g (tkt := tkt)) f := ⟨by intro ⟨t, _⟩; cases t <;> rfl⟩
public
instance: IsRightInverse (g (tkt := tkt)) f := ⟨by intro x; cases x <;> rfl⟩

end Node

public
def Node.mf (tkt: TreeKEMTypes Bytes): NonExtensibleMessageFormat Bytes (Node Bytes tkt) :=
  .isomorphic (.sigma NodeType.mf (Node.internalType.mf tkt)) Node.f Node.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem Node.mf.wf_eq (tkt: TreeKEMTypes Bytes) (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: Node Bytes tkt):
  (Node.mf tkt).Wf pred x = (
    match x with
    | .leaf ln => (LeafNode.mf tkt).Wf pred ln
    | .parent pn => (ParentNode.mf tkt).Wf pred pn
  )
:= by
  cases x <;> simp [Node.mf, Node.g] <;> simp [Node.internalType.mf, Node.internalType]

/-! ## RatchetTree -/

/-- optional<Node> ratchet_tree<V>; -/
public
abbrev RatchetTree (Bytes: Type) [BytesLike Bytes] (tkt: TreeKEMTypes Bytes) :=
  MlsList (MlsOption.mf (Node.mf tkt))

public
def RatchetTree.mf (tkt: TreeKEMTypes Bytes): NonExtensibleMessageFormat Bytes (RatchetTree Bytes tkt) :=
  MlsList.mf (MlsOption.mf (Node.mf tkt))
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem RatchetTree.mf.wf_eq (tkt: TreeKEMTypes Bytes) (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: RatchetTree Bytes tkt):
  (RatchetTree.mf tkt).Wf pred x = ∀ n ∈ x.val, (MlsOption.mf (Node.mf tkt)).Wf pred n
:= by
  simp [RatchetTree.mf]

end MLS.TreeSync
