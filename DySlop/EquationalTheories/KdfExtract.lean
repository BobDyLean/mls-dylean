/-
  Port of the `kdf_extract` part of the KDF section of `DY.Core.Bytes`.

  Compared to `DY.EquationalTheory.KdfExtract` in DyLean,
  the result of `kdfExtract` has the usage `KdfExpandKey "KDF.ExtractedKey" (literal_to_bytes Seq.empty)`.
-/

module

public import DY.Bytes
public import DY.Trace
public import DY.Misc.Instances
public import DY.EquationalTheory.Literal
public import DySlop.EquationalTheories.Common

open DY

namespace DySlop.KdfExtract

public
class CanKdfExtract (Bytes: Type u) where
  /-- Port of `kdf_extract`. -/
  kdfExtract: (salt: Bytes) → (ikm: Bytes) → Bytes

export CanKdfExtract (kdfExtract)

section Constructors

namespace KdfExtract

/-- Port of `KdfExtract`. -/
public
structure BytesPart.Functor (Bytes: Type) where
  salt: Bytes
  ikm: Bytes

public
instance: ALaCarte.FunctorSizeOf BytesPart.Functor where
  sizeOf | {salt, ikm} => sizeOf salt + sizeOf ikm

public
instance: ALaCarte.Representable BytesPart.Functor where
  CtorId := Unit
  ctors | () => { Data := Unit, nRec := 2 }

  toRepr | {salt, ikm} => {
    id := ()
    data := ()
    as := #v[salt, ikm]
  }
  fromRepr
  | {id, data, as} =>
    let salt := as[0]
    let ikm := as[1]
    { salt, ikm }
  fromRepr_toRepr | {salt, ikm} => by rfl
  toRepr_fromRepr
  | {id, data, as} => by
    simp_all <;> grind
  sizeOf_eq | {salt, ikm} => by simp +arith [ALaCarte.FunctorSizeOf.sizeOf]

public instance: ALaCarte.RepresentableDecidableEq BytesPart.Functor where
public instance: ALaCarte.RepresentableOrd BytesPart.Functor where
public instance: Bytes.Part BytesPart.Functor where

public
def BytesPart.length [Bytes.Def]: Bytes.length.Part BytesPart.Functor :=
  fun _ _ =>
    32

end KdfExtract

#combine into Bytes, Bytes.length from
  KdfExtract

variable [Bytes.Def] [Bytes has% KdfExtract]

public
abbrev KdfExtract.BytesPart.Functor.pack (x: KdfExtract.BytesPart.Functor Bytes) := BytesView.pack x

public
instance: CanKdfExtract Bytes where
  kdfExtract salt ikm := ({salt, ikm}: KdfExtract.BytesPart.Functor Bytes).pack

@[simp]
public
theorem length_kdfExtract
  [Bytes.length.Def] [Bytes.length has% KdfExtract]
  (salt ikm: Bytes)
  : Bytes.length (kdfExtract salt ikm) = 32
:= by
  simp only [kdfExtract]
  grind [KdfExtract.BytesPart.length]

end Constructors

section AttackerKnowledge

public
def kdfExtract.attackerKnows [Bytes.Def] [Bytes has% KdfExtract]: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred p out :=
    ∃ salt ikm,
      out = kdfExtract salt ikm ∧
      p salt ∧
      p ikm

#combine [Bytes has% KdfExtract] into Bytes.AttackerKnows.merge from
  kdfExtract

variable [Bytes.Def] [Bytes has% KdfExtract]
variable [ExecTrace.Def] [Trace.BaseAttackerKnows.Def]
variable [Bytes.AttackerKnows.Def] [Bytes.AttackerKnows has% KdfExtract]

public
theorem attackerKnows_kdfExtract
  (salt ikm: Bytes) (tr: ExecTrace)
  : salt.AttackerKnows tr →
    ikm.AttackerKnows tr →
    (kdfExtract salt ikm).AttackerKnows tr
:= by
  intro h_salt h_ikm
  apply Bytes.AttackerKnows.of_operation kdfExtract.attackerKnows
  simp only [kdfExtract.attackerKnows]
  grind

end AttackerKnowledge

section Invariants

section Definition

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes has% DY.Literal]

/-- The usage of the result of `kdfExtract` (`KdfExpandKey "KDF.ExtractedKey" (literal_to_bytes Seq.empty)` in DY*). -/
@[expose]
public
def extractedKeyUsage: Usage :=
  Usage.kdfExpandKey "KDF.ExtractedKey" (DY.Literal.literalToBytes ByteArray.empty)

public
def KdfExtract.BytesPart.invariants: Bytes.Invariants.Part KdfExtract.BytesPart.Functor where
  WellFormed := fun {salt, ikm} rec tr =>
    (rec salt) tr ∧ (rec ikm) tr

  usage := fun {salt := _, ikm := _} _rec _tr =>
    extractedKeyUsage

  label := fun {salt, ikm} rec tr =>
    Label.meet ((rec salt) tr) ((rec ikm) tr)

  Invariant := fun {salt, ikm} rec tr =>
    (rec salt) tr ∧ (rec ikm) tr

public
theorem KdfExtract.BytesPart.invariantsLawful [Bytes.Invariants.Def]: Bytes.Invariants.Part.Lawful KdfExtract.BytesPart.invariants where

end Definition

#combine [Bytes has% DY.Literal] into
  Bytes.Invariants,
  Bytes.Invariants.Lawful
from
  KdfExtract

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes has% KdfExtract] [Bytes has% DY.Literal]
variable [Bytes.Invariants.Def] [Bytes.Invariants has% KdfExtract]

/-- Port of `bytes_well_formed_kdf_extract`. -/
@[simp]
public
theorem kdfExtract.wellFormed
  (salt ikm: Bytes) (tr: ProofTrace)
  : (kdfExtract salt ikm).WellFormed tr = (salt.WellFormed tr ∧ ikm.WellFormed tr)
:= by
  simp [kdfExtract, Bytes.wellFormed_pack, KdfExtract.BytesPart.invariants]

/-- Port of `get_label_kdf_extract`. -/
@[simp]
public
theorem kdfExtract.label
  (salt ikm: Bytes) (tr: ProofTrace)
  : (kdfExtract salt ikm).label tr = Label.meet (salt.label tr) (ikm.label tr)
:= by
  simp [kdfExtract, Bytes.label_pack, KdfExtract.BytesPart.invariants]

/-- The usage of the result of `kdfExtract`. -/
@[simp]
public
theorem kdfExtract.usage
  (salt ikm: Bytes) (tr: ProofTrace)
  : (kdfExtract salt ikm).usage tr = extractedKeyUsage
:= by
  simp [kdfExtract, Bytes.usage_pack, KdfExtract.BytesPart.invariants]

/-- Port of `has_usage_kdf_extract`. -/
public
theorem kdfExtract.hasUsage
  (salt ikm: Bytes) (tr: ProofTrace)
  : (kdfExtract salt ikm).HasUsage extractedKeyUsage tr
:= by
  simp [kdfExtract, Bytes.HasUsage, Bytes.usage_pack, KdfExtract.BytesPart.invariants]

grind_pattern kdfExtract.hasUsage => (kdfExtract salt ikm).HasUsage extractedKeyUsage tr

/-- Port of `bytes_invariant_kdf_extract`. -/
@[simp]
public
theorem kdfExtract.invariant
  (salt ikm: Bytes) (tr: ProofTrace)
  : (kdfExtract salt ikm).Invariant tr = (salt.Invariant tr ∧ ikm.Invariant tr)
:= by
  simp [kdfExtract, Bytes.invariant_pack, KdfExtract.BytesPart.invariants]

end Invariants

section AttackerKnowledgeTheorem

variable [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
variable [Bytes.Def] [Bytes.Invariants.Def]
variable [Bytes has% KdfExtract] [Bytes has% DY.Literal]
variable [Bytes.Invariants has% KdfExtract]

/-- Port of `kdf_extract_preserves_publishability`. -/
public
instance: Bytes.publishable_of_attackerKnows.Part kdfExtract.attackerKnows where
  pf := by
    simp only [kdfExtract.attackerKnows]
    intro out tr h_tr ⟨salt, ikm, ⟨ h_out, h_inputs ⟩⟩
    subst h_out
    simp [Bytes.Publishable]
    grind

end AttackerKnowledgeTheorem
section AttackerKnowledgeTheorem

#combine [Bytes has% KdfExtract] [Bytes has% DY.Literal] [Bytes.Invariants has% KdfExtract] into Bytes.publishable_of_attackerKnows.merge from
  kdfExtract

end AttackerKnowledgeTheorem

end DySlop.KdfExtract
