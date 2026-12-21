module

public import MLS.TreeDEM.Code.NetworkTypes
public import MLS.TreeSync.Code.Extensions

/-!
Sanity checks: every message format of the NetworkTypes is non-ambiguous,
has unique representation, and (for non-extensible formats) consumes its input.
-/

namespace MLS.NetworkTypes.SanityChecks

open Comparse
open MLS MLS.TreeSync MLS.TreeKEM MLS.Bootstrap MLS.TreeDEM

variable {Bytes: Type} [BytesLike Bytes]
variable (tkt: TreeKEMTypes Bytes) (contentType: ContentType)

/-! ## MLS -/

example: (MlsNat.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (MlsNat.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (MlsNat.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (MlsBytes.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (MlsBytes.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (MlsBytes.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (MlsAsciiString.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (MlsAsciiString.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (MlsAsciiString.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (HpkePublicKey.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (HpkePublicKey.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (HpkePublicKey.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (Mac.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (Mac.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (Mac.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (ProtocolVersion.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (ProtocolVersion.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (ProtocolVersion.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (CipherSuite.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (CipherSuite.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (CipherSuite.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (ExtensionType.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (ExtensionType.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (ExtensionType.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (Extension.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (Extension.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (Extension.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (GroupContext.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (GroupContext.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (GroupContext.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (ProposalType.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (ProposalType.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (ProposalType.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (SignaturePublicKey.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (SignaturePublicKey.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (SignaturePublicKey.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (CredentialType.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (CredentialType.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (CredentialType.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (Certificate.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (Certificate.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (Certificate.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (Credential.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (Credential.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (Credential.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: ((MlsList.mf Extension.mf) : NonExtensibleMessageFormat Bytes _).IsUnambiguous := inferInstance
example: ((MlsList.mf Extension.mf) : NonExtensibleMessageFormat Bytes _).HasUniqueRepresentation := inferInstance
example: ((MlsList.mf Extension.mf) : NonExtensibleMessageFormat Bytes _).IsConsuming := inferInstance

example: ((MlsOption.mf Extension.mf) : NonExtensibleMessageFormat Bytes _).IsUnambiguous := inferInstance
example: ((MlsOption.mf Extension.mf) : NonExtensibleMessageFormat Bytes _).HasUniqueRepresentation := inferInstance
example: ((MlsOption.mf Extension.mf) : NonExtensibleMessageFormat Bytes _).IsConsuming := inferInstance

/-! ## TreeSync -/

example: (LeafNodeSource.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (LeafNodeSource.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (LeafNodeSource.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (Capabilities.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (Capabilities.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (Capabilities.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (Lifetime.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (Lifetime.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (Lifetime.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: ((LeafNodeData.mf tkt) : NonExtensibleMessageFormat Bytes _).IsUnambiguous := inferInstance
example: ((LeafNodeData.mf tkt) : NonExtensibleMessageFormat Bytes _).HasUniqueRepresentation := inferInstance
example: ((LeafNodeData.mf tkt) : NonExtensibleMessageFormat Bytes _).IsConsuming := inferInstance

example: ((LeafNode.mf tkt) : NonExtensibleMessageFormat Bytes _).IsUnambiguous := inferInstance
example: ((LeafNode.mf tkt) : NonExtensibleMessageFormat Bytes _).HasUniqueRepresentation := inferInstance
example: ((LeafNode.mf tkt) : NonExtensibleMessageFormat Bytes _).IsConsuming := inferInstance

example: ((LeafNodeTBS.mf tkt) : NonExtensibleMessageFormat Bytes _).IsUnambiguous := inferInstance
example: ((LeafNodeTBS.mf tkt) : NonExtensibleMessageFormat Bytes _).HasUniqueRepresentation := inferInstance
example: ((LeafNodeTBS.mf tkt) : NonExtensibleMessageFormat Bytes _).IsConsuming := inferInstance

example: ((ParentNode.mf tkt) : NonExtensibleMessageFormat Bytes _).IsUnambiguous := inferInstance
example: ((ParentNode.mf tkt) : NonExtensibleMessageFormat Bytes _).HasUniqueRepresentation := inferInstance
example: ((ParentNode.mf tkt) : NonExtensibleMessageFormat Bytes _).IsConsuming := inferInstance

example: (NodeType.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (NodeType.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (NodeType.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: ((Node.mf tkt) : NonExtensibleMessageFormat Bytes _).IsUnambiguous := inferInstance
example: ((Node.mf tkt) : NonExtensibleMessageFormat Bytes _).HasUniqueRepresentation := inferInstance
example: ((Node.mf tkt) : NonExtensibleMessageFormat Bytes _).IsConsuming := inferInstance

example: ((RatchetTree.mf tkt) : NonExtensibleMessageFormat Bytes _).IsUnambiguous := inferInstance
example: ((RatchetTree.mf tkt) : NonExtensibleMessageFormat Bytes _).HasUniqueRepresentation := inferInstance
example: ((RatchetTree.mf tkt) : NonExtensibleMessageFormat Bytes _).IsConsuming := inferInstance

example: (ApplicationIdExt.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (ApplicationIdExt.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (ApplicationIdExt.mf (Bytes := Bytes)).IsConsuming := inferInstance

/-! ## TreeKEM -/

example: (HpkeCiphertext.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (HpkeCiphertext.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (HpkeCiphertext.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (UpdatePathNode.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (UpdatePathNode.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (UpdatePathNode.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (UpdatePath.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (UpdatePath.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (UpdatePath.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (PskType.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (PskType.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (PskType.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (ResumptionPskUsage.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (ResumptionPskUsage.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (ResumptionPskUsage.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (PreSharedKeyId.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (PreSharedKeyId.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (PreSharedKeyId.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (PskLabel.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (PskLabel.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (PskLabel.mf (Bytes := Bytes)).IsConsuming := inferInstance

/-! ## Bootstrap -/

example: ((KeyPackageTBS.mf tkt) : NonExtensibleMessageFormat Bytes _).IsUnambiguous := inferInstance
example: ((KeyPackageTBS.mf tkt) : NonExtensibleMessageFormat Bytes _).HasUniqueRepresentation := inferInstance
example: ((KeyPackageTBS.mf tkt) : NonExtensibleMessageFormat Bytes _).IsConsuming := inferInstance

example: ((KeyPackage.mf tkt) : NonExtensibleMessageFormat Bytes _).IsUnambiguous := inferInstance
example: ((KeyPackage.mf tkt) : NonExtensibleMessageFormat Bytes _).HasUniqueRepresentation := inferInstance
example: ((KeyPackage.mf tkt) : NonExtensibleMessageFormat Bytes _).IsConsuming := inferInstance

example: (KeyPackageRef.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (KeyPackageRef.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (KeyPackageRef.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (GroupInfoTBS.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (GroupInfoTBS.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (GroupInfoTBS.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (GroupInfo.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (GroupInfo.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (GroupInfo.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (PathSecret.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (PathSecret.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (PathSecret.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (GroupSecrets.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (GroupSecrets.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (GroupSecrets.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (EncryptedGroupSecrets.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (EncryptedGroupSecrets.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (EncryptedGroupSecrets.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (Welcome.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (Welcome.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (Welcome.mf (Bytes := Bytes)).IsConsuming := inferInstance

/-! ## TreeDEM -/

example: (Add.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (Add.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (Add.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (Update.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (Update.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (Update.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (Remove.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (Remove.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (Remove.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (PreSharedKey.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (PreSharedKey.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (PreSharedKey.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (Reinit.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (Reinit.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (Reinit.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (ExternalInit.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (ExternalInit.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (ExternalInit.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (GroupContextExtensions.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (GroupContextExtensions.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (GroupContextExtensions.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (ProposalRef.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (ProposalRef.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (ProposalRef.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (Proposal.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (Proposal.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (Proposal.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (ProposalOrRef.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (ProposalOrRef.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (ProposalOrRef.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (Commit.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (Commit.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (Commit.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (SenderType.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (SenderType.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (SenderType.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (Sender.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (Sender.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (Sender.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (WireFormat.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (WireFormat.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (WireFormat.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (ContentType.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (ContentType.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (ContentType.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: ((MlsUntaggedContent.mf contentType) : NonExtensibleMessageFormat Bytes _).IsUnambiguous := inferInstance
example: ((MlsUntaggedContent.mf contentType) : NonExtensibleMessageFormat Bytes _).HasUniqueRepresentation := inferInstance
example: ((MlsUntaggedContent.mf contentType) : NonExtensibleMessageFormat Bytes _).IsConsuming := inferInstance

example: (MlsTaggedContent.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (MlsTaggedContent.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (MlsTaggedContent.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (FramedContent.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (FramedContent.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (FramedContent.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (FramedContentTBS.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (FramedContentTBS.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (FramedContentTBS.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: ((FramedContentAuthData.mf contentType) : NonExtensibleMessageFormat Bytes _).IsUnambiguous := inferInstance
example: ((FramedContentAuthData.mf contentType) : NonExtensibleMessageFormat Bytes _).HasUniqueRepresentation := inferInstance
example: ((FramedContentAuthData.mf contentType) : NonExtensibleMessageFormat Bytes _).IsConsuming := inferInstance

example: (AuthenticatedContent.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (AuthenticatedContent.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (AuthenticatedContent.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (AuthenticatedContentTBM.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (AuthenticatedContentTBM.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (AuthenticatedContentTBM.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (PublicMessage.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (PublicMessage.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (PublicMessage.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (PrivateMessage.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (PrivateMessage.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (PrivateMessage.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: ((PrivateMessageContentData.mf contentType) : NonExtensibleMessageFormat Bytes _).IsUnambiguous := inferInstance
example: ((PrivateMessageContentData.mf contentType) : NonExtensibleMessageFormat Bytes _).HasUniqueRepresentation := inferInstance
example: ((PrivateMessageContentData.mf contentType) : NonExtensibleMessageFormat Bytes _).IsConsuming := inferInstance

example: (ZeroByte.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (ZeroByte.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (ZeroByte.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (PrivateContentAAD.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (PrivateContentAAD.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (PrivateContentAAD.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (SenderData.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (SenderData.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (SenderData.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (SenderDataAAD.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (SenderDataAAD.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (SenderDataAAD.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (ConfirmedTranscriptHashInput.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (ConfirmedTranscriptHashInput.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (ConfirmedTranscriptHashInput.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (InterimTranscriptHashInput.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (InterimTranscriptHashInput.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (InterimTranscriptHashInput.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (Mls10Message.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (Mls10Message.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (Mls10Message.mf (Bytes := Bytes)).IsConsuming := inferInstance

example: (MlsMessage.mf (Bytes := Bytes)).IsUnambiguous := inferInstance
example: (MlsMessage.mf (Bytes := Bytes)).HasUniqueRepresentation := inferInstance
example: (MlsMessage.mf (Bytes := Bytes)).IsConsuming := inferInstance

/-! ## Extensible formats -/

example: (PrivateMessageContent.mf (Bytes := Bytes) contentType).IsUnambiguous := inferInstance
example: (PrivateMessageContent.mf (Bytes := Bytes) contentType).HasUniqueRepresentation := inferInstance

end MLS.NetworkTypes.SanityChecks
