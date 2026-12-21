module

public import MLS.Common.Code.Extensions

/-!
Port of `MLS.TreeSync.Extensions`.
-/

namespace MLS.TreeSync

open Comparse
open MLS

variable {Bytes: Type} [BytesLike Bytes]

/-! ## Extensions parser -/

/-- Port of `application_id_ext_nt`. -/
public
structure ApplicationIdExt (Bytes: Type) [BytesLike Bytes] where
  applicationId: MlsBytes Bytes

public
def ApplicationIdExt.f: MlsBytes Bytes → ApplicationIdExt Bytes :=
  ApplicationIdExt.mk

public
def ApplicationIdExt.g: ApplicationIdExt Bytes → MlsBytes Bytes :=
  ApplicationIdExt.applicationId

public
instance: IsLeftInverse (ApplicationIdExt.g (Bytes := Bytes)) ApplicationIdExt.f := ⟨by intro _; rfl⟩
public
instance: IsRightInverse (ApplicationIdExt.g (Bytes := Bytes)) ApplicationIdExt.f := ⟨by intro _; rfl⟩

public
def ApplicationIdExt.mf: NonExtensibleMessageFormat Bytes (ApplicationIdExt Bytes) :=
  .isomorphic MlsBytes.mf ApplicationIdExt.f ApplicationIdExt.g
deriving NonExtensibleMessageFormat.IsUnambiguous, NonExtensibleMessageFormat.HasUniqueRepresentation, NonExtensibleMessageFormat.IsConsuming

@[simp]
public
theorem ApplicationIdExt.mf.wf_eq (pred: Bytes → Prop) [BytesCompatiblePred pred] (x: ApplicationIdExt Bytes):
  (ApplicationIdExt.mf (Bytes := Bytes)).Wf pred x = pred x.applicationId.val
:= by
  simp [ApplicationIdExt.mf, ApplicationIdExt.g]

/-- Port of `get_application_id_extension`. -/
public
def getApplicationIdExtension (extensions: List (Extension Bytes)): Option (ApplicationIdExt Bytes) :=
  mkGetExtension .applicationId ApplicationIdExt.mf extensions

/-- Port of `set_application_id_extension`. -/
public
def setApplicationIdExtension (extensions: List (Extension Bytes)) (ext: ApplicationIdExt Bytes):
  Result (MlsList (Extension.mf (Bytes := Bytes)))
:=
  mkSetExtension .applicationId ApplicationIdExt.mf extensions ext

end MLS.TreeSync
