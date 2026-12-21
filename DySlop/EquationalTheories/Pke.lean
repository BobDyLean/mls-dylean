/-
  Port of the public-key encryption section of `DY.Core.Bytes`.
-/

module

public import DY.Bytes
public import DY.Trace
public import DY.Misc.Instances
public import DySlop.EquationalTheories.Common

open DY

namespace DySlop.Pke

public
class CanPke (Bytes: Type u) where
  /-- Port of `pk`. -/
  pk: (sk: Bytes) → Bytes
  /-- Port of `pke_enc`. -/
  pkeEnc: (pk: Bytes) → (nonce: Bytes) → (msg: Bytes) → Bytes
  /-- Port of `pke_dec`. -/
  pkeDec: (sk: Bytes) → (msg: Bytes) → Option Bytes

export CanPke (pk)
export CanPke (pkeEnc)
export CanPke (pkeDec)

section Constructors

namespace Pk

/-- Port of `Pk`. -/
public
structure BytesPart.Functor (Bytes: Type) where
  sk: Bytes

public
instance: ALaCarte.FunctorSizeOf BytesPart.Functor where
  sizeOf | {sk} => sizeOf sk

public
instance: ALaCarte.Representable BytesPart.Functor where
  CtorId := Unit
  ctors | () => { Data := Unit, nRec := 1 }

  toRepr | {sk} => {
    id := ()
    data := ()
    as := #v[sk]
  }
  fromRepr
  | {id, data, as} =>
    let sk := as[0]
    { sk }
  fromRepr_toRepr | {sk} => by rfl
  toRepr_fromRepr
  | {id, data, as} => by
    simp_all <;> grind
  sizeOf_eq | {sk} => by simp +arith [ALaCarte.FunctorSizeOf.sizeOf]

public instance: ALaCarte.RepresentableDecidableEq BytesPart.Functor where
public instance: ALaCarte.RepresentableOrd BytesPart.Functor where
public instance: Bytes.Part BytesPart.Functor where

public
def BytesPart.length [Bytes.Def]: Bytes.length.Part BytesPart.Functor :=
  fun _ _ =>
    32

end Pk

namespace PkeEnc

/-- Port of `PkeEnc`. -/
public
structure BytesPart.Functor (Bytes: Type) where
  pk: Bytes
  nonce: Bytes
  msg: Bytes

public
instance: ALaCarte.FunctorSizeOf BytesPart.Functor where
  sizeOf | {pk, nonce, msg} => sizeOf pk + sizeOf nonce + sizeOf msg

public
instance: ALaCarte.Representable BytesPart.Functor where
  CtorId := Unit
  ctors | () => { Data := Unit, nRec := 3 }

  toRepr | {pk, nonce, msg} => {
    id := ()
    data := ()
    as := #v[pk, nonce, msg]
  }
  fromRepr
  | {id, data, as} =>
    let pk := as[0]
    let nonce := as[1]
    let msg := as[2]
    { pk, nonce, msg }
  fromRepr_toRepr | {pk, nonce, msg} => by rfl
  toRepr_fromRepr
  | {id, data, as} => by
    simp_all <;> grind
  sizeOf_eq | {pk, nonce, msg} => by simp +arith [ALaCarte.FunctorSizeOf.sizeOf]

public instance: ALaCarte.RepresentableDecidableEq BytesPart.Functor where
public instance: ALaCarte.RepresentableOrd BytesPart.Functor where
public instance: Bytes.Part BytesPart.Functor where

public
def BytesPart.length [Bytes.Def]: Bytes.length.Part BytesPart.Functor :=
  fun { pk := _, nonce := _, msg } rec =>
    64 + rec msg

end PkeEnc

#combine into Bytes, Bytes.length from
  Pk,
  PkeEnc

variable [Bytes.Def] [Bytes has% Pke]

public abbrev Pk.BytesPart.Functor.pack (x: Pk.BytesPart.Functor Bytes) := BytesView.pack x
public abbrev PkeEnc.BytesPart.Functor.pack (x: PkeEnc.BytesPart.Functor Bytes) := BytesView.pack x

public
instance: CanPke Bytes where
  pk sk :=
    ({sk}: Pk.BytesPart.Functor Bytes).pack

  pkeEnc pk nonce msg :=
    ({pk, nonce, msg}: PkeEnc.BytesPart.Functor Bytes).pack

  pkeDec sk msg :=
    match msg.view? PkeEnc.BytesPart.Functor with
    | some { pk, nonce := _, msg := res } =>
      match pk.view? Pk.BytesPart.Functor with
      | some { sk := sk' } =>
        if sk = sk' then
          some res
        else
          none
      | none => none
    | none => none

/-- Port of `pke_dec_enc`. -/
public
theorem pke_dec_enc
  (sk nonce msg: Bytes)
  : pkeDec sk (pkeEnc (pk sk) nonce msg) = some msg
:= by
  simp only [pkeDec, pkeEnc, pk]
  grind

@[simp]
public
theorem length_pk
  [Bytes.length.Def] [Bytes.length has% Pke]
  (sk: Bytes)
  : Bytes.length (pk sk) = 32
:= by
  simp only [pk]
  grind [Pk.BytesPart.length]

@[simp]
public
theorem length_pkeEnc
  [Bytes.length.Def] [Bytes.length has% Pke]
  (pk nonce msg: Bytes)
  : Bytes.length (pkeEnc pk nonce msg) = 64 + Bytes.length msg
:= by
  simp only [pkeEnc]
  grind [PkeEnc.BytesPart.length]

end Constructors

section AttackerKnowledge

public
def pk.attackerKnows [Bytes.Def] [Bytes has% Pke]: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred p out :=
    ∃ sk,
      out = pk sk ∧
      p sk

public
def pkeEnc.attackerKnows [Bytes.Def] [Bytes has% Pke]: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred p out :=
    ∃ pk nonce msg,
      out = pkeEnc pk nonce msg ∧
      p pk ∧
      p nonce ∧
      p msg

public
def pkeDec.attackerKnows [Bytes.Def] [Bytes has% Pke]: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred p out :=
    ∃ sk msg,
      some out = pkeDec sk msg ∧
      p sk ∧
      p msg

#combine [Bytes has% Pke] into Bytes.AttackerKnows.merge from
  pk,
  pkeEnc,
  pkeDec

variable [Bytes.Def] [Bytes has% Pke]
variable [ExecTrace.Def] [Trace.BaseAttackerKnows.Def]
variable [Bytes.AttackerKnows.Def] [Bytes.AttackerKnows has% Pke]

public
theorem attackerKnows_pk
  (sk: Bytes) (tr: ExecTrace)
  : sk.AttackerKnows tr →
    (pk sk).AttackerKnows tr
:= by
  intro h_sk
  apply Bytes.AttackerKnows.of_operation pk.attackerKnows
  simp only [pk.attackerKnows]
  grind

public
theorem attackerKnows_pkeEnc
  (pk nonce msg: Bytes) (tr: ExecTrace)
  : pk.AttackerKnows tr →
    nonce.AttackerKnows tr →
    msg.AttackerKnows tr →
    (pkeEnc pk nonce msg).AttackerKnows tr
:= by
  intro h_pk h_nonce h_msg
  apply Bytes.AttackerKnows.of_operation pkeEnc.attackerKnows
  simp only [pkeEnc.attackerKnows]
  grind

public
theorem attackerKnows_pkeDec
  (sk msg: Bytes) (tr: ExecTrace)
  : sk.AttackerKnows tr →
    msg.AttackerKnows tr →
    match pkeDec sk msg with
    | none => True
    | some res => res.AttackerKnows tr
:= by
  intro h_sk h_msg
  split
  · trivial
  apply Bytes.AttackerKnows.of_operation pkeDec.attackerKnows
  simp only [pkeDec.attackerKnows]
  grind

end AttackerKnowledge

section Invariants

section Definition

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def]

public
def Pk.BytesPart.invariants: Bytes.Invariants.Part Pk.BytesPart.Functor where
  WellFormed := fun {sk := sk} rec tr =>
    (rec sk) tr

  usage := fun {sk := _} _rec _tr =>
    Usage.nothing

  label := fun {sk := _} _rec _tr =>
    Label.pub

  Invariant := fun {sk := sk} rec tr =>
    (rec sk) tr

public
theorem Pk.BytesPart.invariantsLawful [Bytes.Invariants.Def]: Bytes.Invariants.Part.Lawful Pk.BytesPart.invariants where

end Definition

section PkLemmas

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes has% Pke]
variable [Bytes.Invariants.Def] [Bytes.Invariants has% Pk]

/-- Port of `bytes_well_formed_pk`. -/
@[simp]
public
theorem pk.wellFormed
  (sk: Bytes) (tr: ProofTrace)
  : (pk sk).WellFormed tr = sk.WellFormed tr
:= by
  simp [pk, Bytes.wellFormed_pack, Pk.BytesPart.invariants]

/-- Port of `get_label_pk`. -/
@[simp]
public
theorem pk.label
  (sk: Bytes) (tr: ProofTrace)
  : (pk sk).label tr = Label.pub
:= by
  simp [pk, Bytes.label_pack, Pk.BytesPart.invariants]

/-- Port of `bytes_invariant_pk`. -/
@[simp]
public
theorem pk.invariant
  (sk: Bytes) (tr: ProofTrace)
  : (pk sk).Invariant tr = sk.Invariant tr
:= by
  simp [pk, Bytes.invariant_pack, Pk.BytesPart.invariants]

end PkLemmas

end Invariants

-- Temporarily close the namespace to define `Bytes.skLabel` and `Bytes.SkHasUsage`
end DySlop.Pke

section ExtractSk

variable [Bytes.Def] [Bytes has% DySlop.Pke]

/-- Port of `extract_sk`. -/
public
noncomputable
def DySlop.Pke.extractSk (pk: Bytes): Option Bytes :=
  match pk.view? DySlop.Pke.Pk.BytesPart.Functor with
  | some { sk } =>
    some sk
  | none => none

theorem DySlop.Pke.pk_extractSk (b: Bytes):
  match extractSk b with
  | none => True
  | some sk => b = DySlop.Pke.pk sk
:= by
  simp [extractSk, DySlop.Pke.pk]
  grind

variable [ExecTrace.Def] [ProofTrace.Def]

/-- Port of `extract_sk_preserves_well_formedness`. -/
theorem DySlop.Pke.extractSk.preserves_WellFormed
  [Bytes.Invariants.Def] [Bytes.Invariants has% DySlop.Pke.Pk]
: ExtractPreservesWellFormed extractSk
:= by
  simp [ExtractPreservesWellFormed]
  grind [DySlop.Pke.pk_extractSk, DySlop.Pke.pk.wellFormed]

/-- Port of `get_sk_label`. -/
public
noncomputable
def DY.Bytes.skLabel
  [Bytes.label.Def]
  (pk: Bytes) (tr: ProofTrace): Label
:=
  Bytes.xxxLabel DySlop.Pke.extractSk pk tr

/-- Port of `get_sk_label_pk`. -/
public
theorem DY.Bytes.skLabel_pk
  [Bytes.label.Def]
  (sk: Bytes) (tr: ProofTrace)
  : (DySlop.Pke.pk sk).skLabel tr = sk.label tr
:= by
  simp [Bytes.skLabel, Bytes.xxxLabel, DySlop.Pke.extractSk, DySlop.Pke.pk]
  grind

grind_pattern DY.Bytes.skLabel_pk => (DySlop.Pke.pk sk).skLabel tr

public
theorem DY.Bytes.skLabel.mono
  [Bytes.Invariants.Def] [Bytes.Invariants has% DySlop.Pke.Pk]
  [Bytes.label.mono.Proof]
  (b: Bytes) (tr1 tr2: ProofTrace)
  : b.WellFormed tr1 →
    tr1 ≤ tr2 →
    b.skLabel tr1 = b.skLabel tr2
:= by
  simp only [Bytes.skLabel]
  apply Bytes.xxxLabel.mono DySlop.Pke.extractSk DySlop.Pke.extractSk.preserves_WellFormed

grind_pattern DY.Bytes.skLabel.mono => tr1 ≤ tr2, b.skLabel tr1

public
theorem DY.Bytes.skLabel.mono_fast
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [Bytes.Invariants has% DySlop.Pke.Pk]
  (b: Bytes) (tr1 tr2: ProofTrace)
  : b.Invariant tr1 →
    tr1 ≤ tr2 →
    b.skLabel tr1 = b.skLabel tr2
:= by grind

grind_pattern [grind_mono] DY.Bytes.skLabel.mono_fast => tr1 ≤ tr2, b.skLabel tr1

/-- Port of `has_sk_usage`. -/
public
def DY.Bytes.SkHasUsage
  [Bytes.usage.Def] [Bytes.label.Def]
  (pk: Bytes) (usg: Usage) (tr: ProofTrace): Prop
:=
  Bytes.XXXHasUsage DySlop.Pke.extractSk pk usg tr

/-- Port of `has_sk_usage_pk`. -/
public
theorem DY.Bytes.skHasUsage_pk
  [Bytes.usage.Def] [Bytes.label.Def]
  (sk: Bytes) (usg: Usage) (tr: ProofTrace)
  : (DySlop.Pke.pk sk).SkHasUsage usg tr = sk.HasUsage usg tr
:= by
  simp [Bytes.SkHasUsage, Bytes.XXXHasUsage, DySlop.Pke.extractSk, DySlop.Pke.pk]
  grind

grind_pattern DY.Bytes.skHasUsage_pk => (DySlop.Pke.pk sk).SkHasUsage usg tr

public
theorem DY.Bytes.SkHasUsage.mono
  [Bytes.Invariants.Def] [Bytes.Invariants has% DySlop.Pke.Pk]
  [Bytes.usage.mono.Proof] [Bytes.label.mono.Proof]
  (b: Bytes) (usg: Usage) (tr1 tr2: ProofTrace)
  : b.WellFormed tr1 →
    tr1 ≤ tr2 →
    b.SkHasUsage usg tr1 →
    b.SkHasUsage usg tr2
:= by
  simp only [Bytes.SkHasUsage]
  apply Bytes.XXXHasUsage.mono DySlop.Pke.extractSk DySlop.Pke.extractSk.preserves_WellFormed

grind_pattern DY.Bytes.SkHasUsage.mono => tr1 ≤ tr2, b.SkHasUsage usg tr1

public
theorem DY.Bytes.SkHasUsage.mono_fast
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [Bytes.Invariants has% DySlop.Pke.Pk]
  (b: Bytes) (usg: Usage) (tr1 tr2: ProofTrace)
  : b.Invariant tr1 →
    tr1 ≤ tr2 →
    b.SkHasUsage usg tr1 →
    b.SkHasUsage usg tr2
:= by grind

grind_pattern [grind_mono] DY.Bytes.SkHasUsage.mono_fast => tr1 ≤ tr2, b.SkHasUsage usg tr1

end ExtractSk

namespace DySlop.Pke

section Invariants

section Definition

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def]

/--
  Port of `pke_crypto_predicate`.
  DY* requires `PkeKey? sk_usage`; here, the predicate is defined on all usages.
-/
public
class PkePred where
  Pred: [Bytes.WellFormed.Def] → [Bytes.usage.Def] → [Bytes.label.Def] → (skUsage: Usage) → (pk msg: Bytes) → ProofTrace → Prop

/-- Port of `pke_crypto_predicate.pred_later`. -/
public
class PkePred.Lawful [Bytes.Invariants.Def] [PkePred] where
  pred_mono:
    [Bytes.WellFormed.mono.Proof] → [Bytes.usage.mono.Proof] → [Bytes.label.mono.Proof] →
    ∀ skUsg pk msg tr1 tr2,
      pk.WellFormed tr1 →
      msg.WellFormed tr1 →
      tr1 ≤ tr2 →
      PkePred.Pred skUsg pk msg tr1 →
      PkePred.Pred skUsg pk msg tr2

grind_pattern PkePred.Lawful.pred_mono => tr1 ≤ tr2, PkePred.Pred skUsg pk msg tr1

public
theorem PkePred.Lawful.pred_mono_fast
  [Bytes.Invariants.Def] [PkePred] [PkePred.Lawful] [Bytes.Invariants.Lawful]
  (skUsg: Usage) (pk msg: Bytes) (tr1 tr2: ProofTrace)
  : pk.Invariant tr1 →
    msg.Invariant tr1 →
    tr1 ≤ tr2 →
    PkePred.Pred skUsg pk msg tr1 →
    PkePred.Pred skUsg pk msg tr2
:= by grind

grind_pattern [grind_mono] PkePred.Lawful.pred_mono_fast => tr1 ≤ tr2, PkePred.Pred skUsg pk msg tr1

public
def PkeEnc.BytesPart.invariants [Bytes has% Pke] [PkePred]: Bytes.Invariants.Part PkeEnc.BytesPart.Functor where
  WellFormed := fun {pk, nonce, msg} rec tr =>
    (rec pk) tr ∧
    (rec nonce) tr ∧
    (rec msg) tr

  usage := fun {pk := _, nonce := _, msg := _} _rec _tr =>
    Usage.nothing

  label := fun {pk := _, nonce := _, msg := _} _rec _tr =>
    Label.pub

  Invariant := fun {pk, nonce, msg} rec tr =>
    (rec pk) tr ∧
    (rec nonce) tr ∧
    (rec msg) tr ∧
    (
      (
        ∃ skUsg,
        -- Honest case:
        -- - the key has the usage of asymetric encryption key
        pk.SkHasUsage skUsg tr ∧
        skUsg.type = "PkeKey" ∧
        -- - the custom (protocol-specific) invariant hold (authentication)
        PkePred.Pred skUsg pk msg tr ∧
        -- - the message is less secret than the decryption key
        --   (this is crucial so that decryption preserve publishability)
        (msg.label tr).CanFlow (pk.skLabel tr) tr.erase ∧
        -- - the message is less secret than the nonce
        --   (this is because the standard IND-CCA security assumption
        --   do not give guarantees on the indistinguishability of the message
        --   when the attacker knows the nonce)
        (msg.label tr).CanFlow (nonce.label tr) tr.erase ∧
        -- - the nonce has the correct usage (for the same reason as above)
        nonce.HasUsage Usage.pkeNonce tr
      ) ∨ (
        -- Attacker case:
        -- the attacker knows the message
        (msg.label tr).CanFlow Label.pub tr.erase
      )
    )

public
theorem PkeEnc.BytesPart.invariantsLawful [Bytes has% Pke] [Bytes.Invariants.Def] [Bytes.Invariants has% Pk] [PkePred] [PkePred.Lawful]: Bytes.Invariants.Part.Lawful PkeEnc.BytesPart.invariants where

end Definition

#combine [Bytes has% Pke] [PkePred] into
  Bytes.Invariants,
  Bytes.Invariants.Lawful [Bytes.Invariants has% Pk] [PkePred.Lawful]
from
  Pk,
  PkeEnc

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes has% Pke]
variable [PkePred]
variable [Bytes.Invariants.Def] [Bytes.Invariants has% Pke]

/-- Port of `bytes_well_formed_pke_enc`. -/
@[simp]
public
theorem pkeEnc.wellFormed
  (pk nonce msg: Bytes) (tr: ProofTrace)
  : (pkeEnc pk nonce msg).WellFormed tr = (
      pk.WellFormed tr ∧
      nonce.WellFormed tr ∧
      msg.WellFormed tr
    )
:= by
  simp [pkeEnc, Bytes.wellFormed_pack, PkeEnc.BytesPart.invariants]

/-- Port of `bytes_well_formed_pke_dec`. -/
public
theorem pkeDec.wellFormed
  (sk msg: Bytes) (tr: ProofTrace)
  : match pkeDec sk msg with
    | none => True
    | some plaintext =>
      msg.WellFormed tr → (
        sk.WellFormed tr ∧
        plaintext.WellFormed tr
      )
:= by
  split
  · trivial
  rename_i plaintext heq
  simp only [pkeDec] at heq
  split at heq
  · rename_i pk' nonce res _
    obtain rfl: msg = ({pk := pk', nonce, msg := res}: PkeEnc.BytesPart.Functor Bytes).pack := by grind
    split at heq
    · rename_i sk' _
      obtain rfl: pk' = ({sk := sk'}: Pk.BytesPart.Functor Bytes).pack := by grind
      simp_all [PkeEnc.BytesPart.invariants, Pk.BytesPart.invariants]
    · simp at heq
  · simp at heq

/-- Port of `get_label_pke_enc`. -/
@[simp]
public
theorem pkeEnc.label
  (pk nonce msg: Bytes) (tr: ProofTrace)
  : (pkeEnc pk nonce msg).label tr = Label.pub
:= by
  simp [pkeEnc, Bytes.label_pack, PkeEnc.BytesPart.invariants]

/-- Port of `bytes_invariant_pke_enc`. -/
public
theorem pkeEnc.invariant
  (pk: Bytes) (skUsg: Usage) (nonce msg: Bytes) (tr: ProofTrace)
  : pk.Invariant tr →
    nonce.Invariant tr →
    msg.Invariant tr →
    (msg.label tr).CanFlow (pk.skLabel tr) tr.erase →
    (msg.label tr).CanFlow (nonce.label tr) tr.erase →
    pk.SkHasUsage skUsg tr →
    nonce.HasUsage Usage.pkeNonce tr →
    (
      (
        skUsg.type = "PkeKey" ∧
        PkePred.Pred skUsg pk msg tr
      ) ∨ (
        (msg.label tr).CanFlow Label.pub tr.erase
      )
    ) →
    (pkeEnc pk nonce msg).Invariant tr
:= by
  simp [pkeEnc, Bytes.invariant_pack, PkeEnc.BytesPart.invariants]
  grind

grind_pattern pkeEnc.invariant => (pkeEnc pk nonce msg).Invariant tr, pk.SkHasUsage skUsg tr

/-- Port of `bytes_invariant_pke_dec`. -/
public
theorem pkeDec.invariant
  (sk: Bytes) (skUsg: Usage) (msg: Bytes) (tr: ProofTrace)
  : sk.Invariant tr →
    msg.Invariant tr →
    sk.HasUsage skUsg tr →
    match pkeDec sk msg with
    | none => True
    | some plaintext =>
      plaintext.KnowableBy (sk.label tr) tr ∧
      (
        (
          skUsg.type = "PkeKey" ∧
          PkePred.Pred skUsg (pk sk) plaintext tr
        ) ∨ (
          (plaintext.label tr).CanFlow Label.pub tr.erase
        )
      )
:= by
  intro h_sk h_msg h_usg
  split
  · trivial
  rename_i plaintext heq
  simp only [pkeDec] at heq
  split at heq
  · rename_i pk' nonce res _
    obtain rfl: msg = ({pk := pk', nonce, msg := res}: PkeEnc.BytesPart.Functor Bytes).pack := by grind
    split at heq
    · rename_i sk' _
      obtain rfl: pk' = ({sk := sk'}: Pk.BytesPart.Functor Bytes).pack := by grind
      have := Bytes.hasUsage_inj sk skUsg
      simp_all [Bytes.KnowableBy, pk, PkeEnc.BytesPart.invariants, Pk.BytesPart.invariants, Bytes.skLabel, Bytes.SkHasUsage, Bytes.xxxLabel, Bytes.XXXHasUsage, extractSk]
      grind [Label.canFlow_trans]
    · simp at heq
  · simp at heq

grind_pattern pkeDec.invariant => pkeDec sk msg, msg.Invariant tr, sk.HasUsage skUsg tr

end Invariants

section KeyPredicates

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes has% Pke]
variable [Bytes.Invariants.Def]

/--
  Port of `is_encryption_key`.
  DY* requires `PkeKey? usg`.
-/
public
def IsEncryptionKey (usg: Usage) (l: Label) (b: Bytes) (tr: ProofTrace): Prop :=
  b.Publishable tr ∧
  b.skLabel tr = l ∧
  b.SkHasUsage usg tr

/--
  Port of `is_decryption_key`.
  DY* requires `PkeKey? usg`.
-/
public
def IsDecryptionKey (usg: Usage) (l: Label) (b: Bytes) (tr: ProofTrace): Prop :=
  b.IsSecret l tr ∧
  b.HasUsage usg tr

end KeyPredicates

section AttackerKnowledgeTheorem

variable [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
variable [Bytes.Def] [Bytes.Invariants.Def]
variable [Bytes has% Pke]
variable [PkePred]
variable [Bytes.Invariants has% Pke]

/-- Port of `pk_preserves_publishability`. -/
public
instance: Bytes.publishable_of_attackerKnows.Part pk.attackerKnows where
  pf := by
    simp only [pk.attackerKnows]
    intro out tr h_tr ⟨sk, ⟨ h_out, h_sk ⟩⟩
    subst h_out
    simp_all [Bytes.Publishable]
    grind

/-- Port of `pke_enc_preserves_publishability`. -/
public
instance: Bytes.publishable_of_attackerKnows.Part pkeEnc.attackerKnows where
  pf := by
    simp only [pkeEnc.attackerKnows]
    intro out tr h_tr ⟨pk, nonce, msg, ⟨ h_out, h_inputs ⟩⟩
    subst h_out
    simp_all [Bytes.Publishable]
    simp [pkeEnc, Bytes.invariant_pack, PkeEnc.BytesPart.invariants]
    grind

/-- Port of `pke_dec_preserves_publishability`. -/
public
instance: Bytes.publishable_of_attackerKnows.Part pkeDec.attackerKnows where
  pf := by
    simp only [pkeDec.attackerKnows]
    intro out tr h_tr ⟨sk, msg, ⟨ h_out, h_sk, h_msg ⟩⟩
    simp only [pkeDec] at h_out
    split at h_out
    · rename_i pk' nonce res _
      obtain rfl: msg = ({pk := pk', nonce, msg := res}: PkeEnc.BytesPart.Functor Bytes).pack := by grind
      split at h_out
      · rename_i sk' _
        obtain rfl: pk' = ({sk := sk'}: Pk.BytesPart.Functor Bytes).pack := by grind
        simp_all [Bytes.Publishable, PkeEnc.BytesPart.invariants, Pk.BytesPart.invariants, Bytes.skLabel, Bytes.xxxLabel, extractSk]
        grind [Label.canFlow_trans]
      · simp at h_out
    · simp at h_out

end AttackerKnowledgeTheorem
section AttackerKnowledgeTheorem

#combine [Bytes has% Pke] [PkePred] [Bytes.Invariants has% Pke] into Bytes.publishable_of_attackerKnows.merge from
  pk,
  pkeEnc,
  pkeDec

end AttackerKnowledgeTheorem

end DySlop.Pke
