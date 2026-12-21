module

public import MLS.Common.Code.NetworkTypes
public import MLS.Common.Code.Crypto.Builtins

/-!
Port of `MLS.Crypto.Derived`.

Port-specific differences:
- Labels are plain `String`s: the refinement `valid_label` (ASCII, short enough)
  is checked at runtime by `getMlsLabel`.
- Formats are written by hand, as in `MLS.NetworkTypes`.
-/

namespace MLS

open Comparse

variable {Bytes: Type} [CryptoBytes Bytes]

/-- Port of `available_ciphersuite_from_network`. -/
public
def availableCiphersuiteFromNetwork: CipherSuite → Result AvailableCiphersuite
  | .mls_128_dhkemx25519_aes128gcm_sha256_ed25519 => pure .mls_128_dhkemx25519_aes128gcm_sha256_ed25519
  | .mls_128_dhkemp256_aes128gcm_sha256_p256 => pure .mls_128_dhkemp256_aes128gcm_sha256_p256
  | .mls_128_dhkemx25519_chacha20poly1305_sha256_ed25519 => pure .mls_128_dhkemx25519_chacha20poly1305_sha256_ed25519
  | .mls_256_dhkemx448_aes256gcm_sha512_ed448 => pure .mls_256_dhkemx448_aes256gcm_sha512_ed448
  | .mls_256_dhkemp521_aes256gcm_sha512_p521 => pure .mls_256_dhkemp521_aes256gcm_sha512_p521
  | .mls_256_dhkemx448_chacha20poly1305_sha512_ed448 => pure .mls_256_dhkemx448_chacha20poly1305_sha512_ed448
  | .mls_256_dhkemp384_aes256gcm_sha384_p384 => pure .mls_256_dhkemp384_aes256gcm_sha384_p384
  | .reserved | .unknown .. => Result.error "available_ciphersuite_from_network: ciphersuite not available"

/-- Port of `available_ciphersuite_to_network`. -/
public
def availableCiphersuiteToNetwork: AvailableCiphersuite → CipherSuite
  | .mls_128_dhkemx25519_aes128gcm_sha256_ed25519 => .mls_128_dhkemx25519_aes128gcm_sha256_ed25519
  | .mls_128_dhkemp256_aes128gcm_sha256_p256 => .mls_128_dhkemp256_aes128gcm_sha256_p256
  | .mls_128_dhkemx25519_chacha20poly1305_sha256_ed25519 => .mls_128_dhkemx25519_chacha20poly1305_sha256_ed25519
  | .mls_256_dhkemx448_aes256gcm_sha512_ed448 => .mls_256_dhkemx448_aes256gcm_sha512_ed448
  | .mls_256_dhkemp521_aes256gcm_sha512_p521 => .mls_256_dhkemp521_aes256gcm_sha512_p521
  | .mls_256_dhkemx448_chacha20poly1305_sha512_ed448 => .mls_256_dhkemx448_chacha20poly1305_sha512_ed448
  | .mls_256_dhkemp384_aes256gcm_sha384_p384 => .mls_256_dhkemp384_aes256gcm_sha384_p384

public
theorem availableCiphersuiteFromNetwork_toNetwork (cs: AvailableCiphersuite):
  availableCiphersuiteFromNetwork (availableCiphersuiteToNetwork cs) = pure cs
:= by
  cases cs <;> rfl

/-! ## Helper functions with refined types -/

/-- Port of `mk_mls_bytes`. -/
@[expose]
public
def mkMlsBytes {Bytes: Type} [BytesLike Bytes] (b: Bytes) (funName varName: String): Result (MlsBytes Bytes) :=
  if h: mlsNatPred (BytesLike.length b) then
    pure ⟨b, h⟩
  else
    Result.error s!"{funName}: {varName} too long"

/-- Port of `mk_mls_list`. -/
@[expose]
public
def mkMlsList {Bytes: Type} [BytesLike Bytes] {α: Type} {mf: NonExtensibleMessageFormat Bytes α} [mf.IsConsuming]
  (l: List α) (funName varName: String): Result (MlsList mf)
:=
  if h: mlsNatPred (BytesLike.length ((ExtensibleMessageFormat.list mf).serialize l)) then
    pure ⟨l, h⟩
  else
    Result.error s!"{funName}: {varName} too long"

public
def mkMlsAsciiString {Bytes: Type} [BytesLike Bytes] (s: String) (funName varName: String): Result (MlsAsciiString (Bytes := Bytes)) :=
  if h: isAsciiString s then
    let s: Subtype isAsciiString := ⟨s, h⟩
    if h': mlsNatPred (BytesLike.length ((ExtensibleMessageFormat.subtype (Bytes := Bytes) .string isAsciiString).serialize s)) then
      pure ⟨s, h'⟩
    else
      Result.error s!"{funName}: {varName} too long"
  else
    Result.error s!"{funName}: {varName} is not ASCII"

/-- Port of `mk_hpke_public_key`. -/
@[expose]
public
def mkHpkePublicKey (b: Bytes) (funName varName: String): Result Bytes :=
  if BytesLike.length b = CryptoBytes.hpkePublicKeyLength Bytes then
    pure b
  else
    Result.error s!"{funName}: {varName} has bad length"

/-- Port of `mk_hpke_private_key`. -/
public
def mkHpkePrivateKey (b: Bytes) (funName varName: String): Result Bytes :=
  if BytesLike.length b = CryptoBytes.hpkePrivateKeyLength Bytes then
    pure b
  else
    Result.error s!"{funName}: {varName} has bad length"

/-- Port of `mk_hpke_kem_output`. -/
@[expose]
public
def mkHpkeKemOutput (b: Bytes) (funName varName: String): Result Bytes :=
  if BytesLike.length b = CryptoBytes.hpkeKemOutputLength Bytes then
    pure b
  else
    Result.error s!"{funName}: {varName} has bad length"

/-- Port of `mk_nat_lbytes` (for `nat_lbytes 2`). -/
@[expose]
public
def mkUInt16 (n: Nat) (funName varName: String): Result UInt16 :=
  if n < 2^16 then pure n.toUInt16 else Result.error s!"{funName}: {varName} too big"

/-- Port of `mk_nat_lbytes` (for `nat_lbytes 4`). -/
public
def mkUInt32 (n: Nat) (funName varName: String): Result UInt32 :=
  if n < 2^32 then pure n.toUInt32 else Result.error s!"{funName}: {varName} too big"

@[expose]
public
def serializeNE {Bytes: Type} [BytesLike Bytes] {α: Type} (mf: NonExtensibleMessageFormat Bytes α) (x: α): Bytes :=
  mf.toExtensible.serialize x

/-! ## SignWithLabel / VerifyWithLabel -/

/--
struct {
    opaque label<V>;
    opaque content<V>;
} SignContent;
-/
public
structure SignContent (Bytes: Type) [BytesLike Bytes] where
  label: MlsAsciiString (Bytes := Bytes)
  content: MlsBytes Bytes

namespace SignContent

public
def f {Bytes: Type} [BytesLike Bytes]: MlsAsciiString (Bytes := Bytes) × MlsBytes Bytes → SignContent Bytes :=
  fun (label, content) => { label, content }

public
def g {Bytes: Type} [BytesLike Bytes]: SignContent Bytes → MlsAsciiString (Bytes := Bytes) × MlsBytes Bytes :=
  fun { label, content } => (label, content)

public
instance {Bytes: Type} [BytesLike Bytes]: IsLeftInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩
public
instance {Bytes: Type} [BytesLike Bytes]: IsRightInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩

end SignContent

public
def SignContent.mf {Bytes: Type} [BytesLike Bytes]: NonExtensibleMessageFormat Bytes (SignContent Bytes) :=
  .isomorphic (.prod MlsAsciiString.mf MlsBytes.mf) SignContent.f SignContent.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem SignContent.mf.wf_eq {Bytes: Type} [BytesLike Bytes] (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: SignContent Bytes):
  (SignContent.mf (Bytes := Bytes)).Wf pred x = pred x.content.val
:= by
  simp [SignContent.mf, SignContent.g]

/-- Port of `get_mls_label`. -/
public
def getMlsLabel {Bytes: Type} [BytesLike Bytes] (label: String): Result (MlsAsciiString (Bytes := Bytes)) :=
  mkMlsAsciiString ("MLS 1.0 " ++ label) "get_mls_label" "label"

/-- Port of `get_sign_content`. -/
public
def getSignContent (label: String) (content: MlsBytes Bytes): Result Bytes := do
  let label ← getMlsLabel label
  pure (serializeNE SignContent.mf { label, content })

/-- Port of `sign_with_label`. -/
public
def signWithLabel (signatureKey: Bytes) (label: String) (content: Bytes) (entropy: Bytes): Result Bytes := do
  let content ← mkMlsBytes content "sign_with_label" "content"
  let signContent ← getSignContent label content
  CryptoBytes.signSign signatureKey signContent entropy

/-- Port of `verify_with_label`. -/
public
def verifyWithLabel (verificationKey: Bytes) (label: String) (content: Bytes) (signature: Bytes): Bool :=
  match (do
    let content ← mkMlsBytes content "verify_with_label" "content"
    getSignContent label content
  : Result Bytes) with
  | .success signContent => CryptoBytes.signVerify verificationKey signContent signature
  | _ => false

/-! ## ExpandWithLabel / DeriveSecret -/

/--
struct {
    uint16 length;
    opaque label<V>;
    opaque context<V>;
} KDFLabel;
-/
public
structure KdfLabel (Bytes: Type) [BytesLike Bytes] where
  length: UInt16
  label: MlsAsciiString (Bytes := Bytes)
  context: MlsBytes Bytes

namespace KdfLabel

public
def f {Bytes: Type} [BytesLike Bytes]: UInt16 × MlsAsciiString (Bytes := Bytes) × MlsBytes Bytes → KdfLabel Bytes :=
  fun (length, label, context) => { length, label, context }

public
def g {Bytes: Type} [BytesLike Bytes]: KdfLabel Bytes → UInt16 × MlsAsciiString (Bytes := Bytes) × MlsBytes Bytes :=
  fun { length, label, context } => (length, label, context)

public
instance {Bytes: Type} [BytesLike Bytes]: IsLeftInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩
public
instance {Bytes: Type} [BytesLike Bytes]: IsRightInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩

end KdfLabel

public
def KdfLabel.mf {Bytes: Type} [BytesLike Bytes]: NonExtensibleMessageFormat Bytes (KdfLabel Bytes) :=
  .isomorphic (.prod .uint16BE (.prod MlsAsciiString.mf MlsBytes.mf)) KdfLabel.f KdfLabel.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem KdfLabel.mf.wf_eq {Bytes: Type} [BytesLike Bytes] (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: KdfLabel Bytes):
  (KdfLabel.mf (Bytes := Bytes)).Wf pred x = pred x.context.val
:= by
  simp [KdfLabel.mf, KdfLabel.g]

/-- Port of `expand_with_label`. -/
public
def expandWithLabel (secret: Bytes) (label: String) (context: Bytes) (len: Nat): Result Bytes := do
  let length ← mkUInt16 len "expand_with_label" "len"
  let context ← mkMlsBytes context "expand_with_label" "context"
  let label ← getMlsLabel label
  let kdfLabel := serializeNE KdfLabel.mf { length, label, context }
  CryptoBytes.kdfExpand secret kdfLabel len

/-- Port of `derive_secret`. -/
@[expose]
public
def deriveSecret (secret: Bytes) (label: String): Result Bytes :=
  expandWithLabel secret label BytesLike.empty (CryptoBytes.kdfLength Bytes)

/-! ## EncryptWithLabel / DecryptWithLabel -/

/--
struct {
  opaque label<V>;
  opaque context<V>;
} EncryptContext;
-/
public
structure EncryptContext (Bytes: Type) [BytesLike Bytes] where
  label: MlsAsciiString (Bytes := Bytes)
  context: MlsBytes Bytes

namespace EncryptContext

public
def f {Bytes: Type} [BytesLike Bytes]: MlsAsciiString (Bytes := Bytes) × MlsBytes Bytes → EncryptContext Bytes :=
  fun (label, context) => { label, context }

public
def g {Bytes: Type} [BytesLike Bytes]: EncryptContext Bytes → MlsAsciiString (Bytes := Bytes) × MlsBytes Bytes :=
  fun { label, context } => (label, context)

public
instance {Bytes: Type} [BytesLike Bytes]: IsLeftInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩
public
instance {Bytes: Type} [BytesLike Bytes]: IsRightInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩

end EncryptContext

public
def EncryptContext.mf {Bytes: Type} [BytesLike Bytes]: NonExtensibleMessageFormat Bytes (EncryptContext Bytes) :=
  .isomorphic (.prod MlsAsciiString.mf MlsBytes.mf) EncryptContext.f EncryptContext.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem EncryptContext.mf.wf_eq {Bytes: Type} [BytesLike Bytes] (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: EncryptContext Bytes):
  (EncryptContext.mf (Bytes := Bytes)).Wf pred x = pred x.context.val
:= by
  simp [EncryptContext.mf, EncryptContext.g]

/-- Port of `compute_encryption_context`. -/
public
def computeEncryptionContext (label: String) (context: Bytes): Result Bytes := do
  let context ← mkMlsBytes context "compute_encryption_context" "context"
  let label ← getMlsLabel label
  pure (serializeNE EncryptContext.mf { label, context })

/-- Port of `encrypt_with_label`. -/
public
def encryptWithLabel (pkR: Bytes) (label: String) (context: Bytes) (plaintext: Bytes) (entropy: Bytes): Result (Bytes × Bytes) := do
  let contextBytes ← computeEncryptionContext label context
  CryptoBytes.hpkeEncrypt pkR contextBytes BytesLike.empty plaintext entropy

/-- Port of `decrypt_with_label`. -/
public
def decryptWithLabel (skR: Bytes) (label: String) (context: Bytes) (kemOutput: Bytes) (ciphertext: Bytes): Result Bytes := do
  let contextBytes ← computeEncryptionContext label context
  CryptoBytes.hpkeDecrypt kemOutput skR contextBytes BytesLike.empty ciphertext

/-! ## Ref hash -/

/--
struct {
  opaque label<V>;
  opaque value<V>;
} RefHashInput;
-/
public
structure RefHashInput (Bytes: Type) [BytesLike Bytes] where
  label: MlsAsciiString (Bytes := Bytes)
  value: MlsBytes Bytes

namespace RefHashInput

public
def f {Bytes: Type} [BytesLike Bytes]: MlsAsciiString (Bytes := Bytes) × MlsBytes Bytes → RefHashInput Bytes :=
  fun (label, value) => { label, value }

public
def g {Bytes: Type} [BytesLike Bytes]: RefHashInput Bytes → MlsAsciiString (Bytes := Bytes) × MlsBytes Bytes :=
  fun { label, value } => (label, value)

public
instance {Bytes: Type} [BytesLike Bytes]: IsLeftInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩
public
instance {Bytes: Type} [BytesLike Bytes]: IsRightInverse (g (Bytes := Bytes)) f := ⟨by intro _; rfl⟩

end RefHashInput

public
def RefHashInput.mf {Bytes: Type} [BytesLike Bytes]: NonExtensibleMessageFormat Bytes (RefHashInput Bytes) :=
  .isomorphic (.prod MlsAsciiString.mf MlsBytes.mf) RefHashInput.f RefHashInput.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem RefHashInput.mf.wf_eq {Bytes: Type} [BytesLike Bytes] (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: RefHashInput Bytes):
  (RefHashInput.mf (Bytes := Bytes)).Wf pred x = pred x.value.val
:= by
  simp [RefHashInput.mf, RefHashInput.g]

/--
Port of `ref_hash`.
Unlike the other labelled functions, the label is used as-is (no "MLS 1.0 " prefix).
-/
public
def refHash (label: String) (value: Bytes): Result Bytes := do
  let label ← mkMlsAsciiString label "ref_hash" "label"
  let value ← mkMlsBytes value "ref_hash" "value"
  let hashContent := serializeNE RefHashInput.mf { label, value }
  CryptoBytes.hashHash hashContent

/-- Port of `make_keypackage_ref`. -/
public
def makeKeypackageRef (buf: Bytes): Result Bytes :=
  refHash "MLS 1.0 KeyPackage Reference" buf

/-- Port of `make_proposal_ref`. -/
public
def makeProposalRef (buf: Bytes): Result Bytes :=
  refHash "MLS 1.0 Proposal Reference" buf

/-! ## Randomness -/

/--
Port of `split_randomness`.
`l1` (implicit in MLS*) gives the lengths of the bytes of the first part.
MLS* requires the randomness to have at least `l1.length` bytes (`randomness bytes (l1@l2)`); otherwise, this function fails.
-/
@[expose]
public
def splitRandomness {Bytes: Type}: (l1: List Nat) → Randomness Bytes → Result (Randomness Bytes × Randomness Bytes)
  | [], r => pure (mkEmptyRandomness Bytes, r)
  | _::t1, r => do
    let (rh, rt) ← destRandomness r
    let (rt1, rl2) ← splitRandomness t1 rt
    pure (mkRandomness (rh, rt1), rl2)

/-! ## Zero vector -/

/-- Port of `mk_zero_vector`. -/
@[expose]
public
def mkZeroVector {Bytes: Type} [BytesLike Bytes] (n: Nat): Bytes :=
  BytesLike.fromByteArray ⟨Array.replicate n 0⟩

/-- Port of `zero_vector`. -/
@[expose]
public
def zeroVector: Bytes :=
  mkZeroVector (CryptoBytes.kdfLength Bytes)

end MLS
