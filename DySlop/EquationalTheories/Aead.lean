/-
  Port of the AEAD section of `DY.Core.Bytes`.
-/

module

public import DY.Bytes
public import DY.Trace
public import DY.Misc.Instances
public import DySlop.EquationalTheories.Common

open DY

namespace DySlop.Aead

public
class CanAead (Bytes: Type u) where
  /-- Port of `aead_enc`. -/
  aeadEnc: (key: Bytes) → (nonce: Bytes) → (msg: Bytes) → (ad: Bytes) → Bytes
  /-- Port of `aead_dec`. -/
  aeadDec: (key: Bytes) → (nonce: Bytes) → (msg: Bytes) → (ad: Bytes) → Option Bytes

export CanAead (aeadEnc)
export CanAead (aeadDec)

section Constructors

namespace AeadEnc

/-- Port of `AeadEnc`. -/
public
structure BytesPart.Functor (Bytes: Type) where
  key: Bytes
  nonce: Bytes
  msg: Bytes
  ad: Bytes

public
instance: ALaCarte.FunctorSizeOf BytesPart.Functor where
  sizeOf | {key, nonce, msg, ad} => sizeOf key + sizeOf nonce + sizeOf msg + sizeOf ad

public
instance: ALaCarte.Representable BytesPart.Functor where
  CtorId := Unit
  ctors | () => { Data := Unit, nRec := 4 }

  toRepr | {key, nonce, msg, ad} => {
    id := ()
    data := ()
    as := #v[key, nonce, msg, ad]
  }
  fromRepr
  | {id, data, as} =>
    let key := as[0]
    let nonce := as[1]
    let msg := as[2]
    let ad := as[3]
    { key, nonce, msg, ad }
  fromRepr_toRepr | {key, nonce, msg, ad} => by rfl
  toRepr_fromRepr
  | {id, data, as} => by
    simp_all <;> grind
  sizeOf_eq | {key, nonce, msg, ad} => by simp +arith [ALaCarte.FunctorSizeOf.sizeOf]

public instance: ALaCarte.RepresentableDecidableEq BytesPart.Functor where
public instance: ALaCarte.RepresentableOrd BytesPart.Functor where
public instance: Bytes.Part BytesPart.Functor where

public
def BytesPart.length [Bytes.Def]: Bytes.length.Part BytesPart.Functor :=
  fun { key := _, nonce := _, msg, ad := _ } rec =>
    16 + rec msg

end AeadEnc

#combine into Bytes, Bytes.length from
  AeadEnc

variable [Bytes.Def] [Bytes has% Aead]

public
abbrev AeadEnc.BytesPart.Functor.pack (x: AeadEnc.BytesPart.Functor Bytes) := BytesView.pack x

public
instance: CanAead Bytes where
  aeadEnc key nonce msg ad :=
    ({key, nonce, msg, ad}: AeadEnc.BytesPart.Functor Bytes).pack

  aeadDec key nonce msg ad :=
    match msg.view? AeadEnc.BytesPart.Functor with
    | some { key := key', nonce := nonce', msg := res, ad := ad' } =>
      if key = key' ∧ nonce = nonce' ∧ ad = ad' then
        some res
      else
        none
    | none => none

/-- Port of `aead_dec_enc`. -/
public
theorem aead_dec_enc
  (key nonce msg ad: Bytes)
  : aeadDec key nonce (aeadEnc key nonce msg ad) ad = some msg
:= by
  simp only [aeadDec, aeadEnc]
  grind

@[simp]
public
theorem length_aeadEnc
  [Bytes.length.Def] [Bytes.length has% Aead]
  (key nonce msg ad: Bytes)
  : Bytes.length (aeadEnc key nonce msg ad) = 16 + Bytes.length msg
:= by
  simp only [aeadEnc]
  grind [AeadEnc.BytesPart.length]

end Constructors

section AttackerKnowledge

public
def aeadEnc.attackerKnows [Bytes.Def] [Bytes has% Aead]: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred p out :=
    ∃ key nonce msg ad,
      out = aeadEnc key nonce msg ad ∧
      p key ∧
      p nonce ∧
      p msg ∧
      p ad

public
def aeadDec.attackerKnows [Bytes.Def] [Bytes has% Aead]: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred p out :=
    ∃ key nonce msg ad,
      some out = aeadDec key nonce msg ad ∧
      p key ∧
      p nonce ∧
      p msg ∧
      p ad

#combine [Bytes has% Aead] into Bytes.AttackerKnows.merge from
  aeadEnc,
  aeadDec

variable [Bytes.Def] [Bytes has% Aead]
variable [ExecTrace.Def] [Trace.BaseAttackerKnows.Def]
variable [Bytes.AttackerKnows.Def] [Bytes.AttackerKnows has% Aead]

public
theorem attackerKnows_aeadEnc
  (key nonce msg ad: Bytes) (tr: ExecTrace)
  : key.AttackerKnows tr →
    nonce.AttackerKnows tr →
    msg.AttackerKnows tr →
    ad.AttackerKnows tr →
    (aeadEnc key nonce msg ad).AttackerKnows tr
:= by
  intro h_key h_nonce h_msg h_ad
  apply Bytes.AttackerKnows.of_operation aeadEnc.attackerKnows
  simp only [aeadEnc.attackerKnows]
  grind

public
theorem attackerKnows_aeadDec
  (key nonce msg ad: Bytes) (tr: ExecTrace)
  : key.AttackerKnows tr →
    nonce.AttackerKnows tr →
    msg.AttackerKnows tr →
    ad.AttackerKnows tr →
    match aeadDec key nonce msg ad with
    | none => True
    | some res => res.AttackerKnows tr
:= by
  intro h_key h_nonce h_msg h_ad
  split
  · trivial
  apply Bytes.AttackerKnows.of_operation aeadDec.attackerKnows
  simp only [aeadDec.attackerKnows]
  grind

end AttackerKnowledge

section Invariants

section Definition

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def]

/--
  Port of `aead_crypto_predicate`.
  DY* requires `AeadKey? key_usage`; here, the predicate is defined on all usages.
-/
public
class AeadPred where
  Pred: [Bytes.WellFormed.Def] → [Bytes.usage.Def] → [Bytes.label.Def] → (keyUsage: Usage) → (key nonce msg ad: Bytes) → ProofTrace → Prop

/-- Port of `aead_crypto_predicate.pred_later`. -/
public
class AeadPred.Lawful [Bytes.Invariants.Def] [AeadPred] where
  pred_mono:
    [Bytes.WellFormed.mono.Proof] → [Bytes.usage.mono.Proof] → [Bytes.label.mono.Proof] →
    ∀ keyUsg key nonce msg ad tr1 tr2,
      key.WellFormed tr1 →
      nonce.WellFormed tr1 →
      msg.WellFormed tr1 →
      ad.WellFormed tr1 →
      tr1 ≤ tr2 →
      AeadPred.Pred keyUsg key nonce msg ad tr1 →
      AeadPred.Pred keyUsg key nonce msg ad tr2

grind_pattern AeadPred.Lawful.pred_mono => tr1 ≤ tr2, AeadPred.Pred keyUsg key nonce msg ad tr1

public
theorem AeadPred.Lawful.pred_mono_fast
  [Bytes.Invariants.Def] [AeadPred] [AeadPred.Lawful] [Bytes.Invariants.Lawful]
  (keyUsg: Usage) (key nonce msg ad: Bytes) (tr1 tr2: ProofTrace)
  : key.Invariant tr1 →
    nonce.Invariant tr1 →
    msg.Invariant tr1 →
    ad.Invariant tr1 →
    tr1 ≤ tr2 →
    AeadPred.Pred keyUsg key nonce msg ad tr1 →
    AeadPred.Pred keyUsg key nonce msg ad tr2
:= by grind

grind_pattern [grind_mono] AeadPred.Lawful.pred_mono_fast => tr1 ≤ tr2, AeadPred.Pred keyUsg key nonce msg ad tr1

public
def AeadEnc.BytesPart.invariants [AeadPred]: Bytes.Invariants.Part AeadEnc.BytesPart.Functor where
  WellFormed := fun {key, nonce, msg, ad} rec tr =>
    (rec key) tr ∧
    (rec nonce) tr ∧
    (rec msg) tr ∧
    (rec ad) tr

  usage := fun {key := _, nonce := _, msg := _, ad := _} _rec _tr =>
    Usage.nothing

  label := fun {key := _, nonce := _, msg := _, ad := _} _rec _tr =>
    Label.pub

  Invariant := fun {key, nonce, msg, ad} rec tr =>
    (rec key) tr ∧
    (rec nonce) tr ∧
    (rec msg) tr ∧
    (rec ad) tr ∧
    -- the nonce is a public value
    -- (e.g. it is often transmitted on the network)
    (nonce.label tr).CanFlow Label.pub tr.erase ∧
    -- the standard IND-CCA assumption do not guarantee indistinguishability of additional data,
    -- hence it must flow to public
    (ad.label tr).CanFlow Label.pub tr.erase ∧
    (
      (
        ∃ keyUsg,
        -- Honest case:
        -- - the key has the usage of AEAD key
        key.HasUsage keyUsg tr ∧
        keyUsg.type = "AeadKey" ∧
        -- - the custom (protocol-specific) invariant hold (authentication)
        AeadPred.Pred keyUsg key nonce msg ad tr ∧
        -- - the message is less secret than the key
        --   (this is crucial so that decryption preserve publishability)
        (msg.label tr).CanFlow (key.label tr) tr.erase
      ) ∨ (
        -- Attacker case:
        -- the key and message are both public
        (key.label tr).CanFlow Label.pub tr.erase ∧
        (msg.label tr).CanFlow Label.pub tr.erase
      )
    )

public
theorem AeadEnc.BytesPart.invariantsLawful [Bytes.Invariants.Def] [AeadPred] [AeadPred.Lawful]: Bytes.Invariants.Part.Lawful AeadEnc.BytesPart.invariants where

end Definition

#combine [AeadPred] into
  Bytes.Invariants,
  Bytes.Invariants.Lawful [AeadPred.Lawful]
from
  AeadEnc

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes has% Aead]
variable [AeadPred]
variable [Bytes.Invariants.Def] [Bytes.Invariants has% Aead]

/-- Port of `bytes_well_formed_aead_enc`. -/
@[simp]
public
theorem aeadEnc.wellFormed
  (key nonce msg ad: Bytes) (tr: ProofTrace)
  : (aeadEnc key nonce msg ad).WellFormed tr = (
      key.WellFormed tr ∧
      nonce.WellFormed tr ∧
      msg.WellFormed tr ∧
      ad.WellFormed tr
    )
:= by
  simp [aeadEnc, Bytes.wellFormed_pack, AeadEnc.BytesPart.invariants]

/-- Port of `bytes_well_formed_aead_dec`. -/
public
theorem aeadDec.wellFormed
  (key nonce msg ad: Bytes) (tr: ProofTrace)
  : match aeadDec key nonce msg ad with
    | none => True
    | some plaintext =>
      msg.WellFormed tr = (
        key.WellFormed tr ∧
        nonce.WellFormed tr ∧
        plaintext.WellFormed tr ∧
        ad.WellFormed tr
      )
:= by
  split
  · trivial
  rename_i plaintext heq
  simp only [aeadDec] at heq
  split at heq
  · rename_i key' nonce' res ad' _
    obtain rfl: msg = ({key := key', nonce := nonce', msg := res, ad := ad'}: AeadEnc.BytesPart.Functor Bytes).pack := by grind
    simp_all [AeadEnc.BytesPart.invariants]
  · simp at heq

/-- Port of `get_label_aead_enc`. -/
@[simp]
public
theorem aeadEnc.label
  (key nonce msg ad: Bytes) (tr: ProofTrace)
  : (aeadEnc key nonce msg ad).label tr = Label.pub
:= by
  simp [aeadEnc, Bytes.label_pack, AeadEnc.BytesPart.invariants]

/-- Port of `bytes_invariant_aead_enc`. -/
public
theorem aeadEnc.invariant
  (key: Bytes) (keyUsg: Usage) (nonce msg ad: Bytes) (tr: ProofTrace)
  : key.Invariant tr →
    nonce.Invariant tr →
    msg.Invariant tr →
    ad.Invariant tr →
    (nonce.label tr).CanFlow Label.pub tr.erase →
    (ad.label tr).CanFlow Label.pub tr.erase →
    (msg.label tr).CanFlow (key.label tr) tr.erase →
    key.HasUsage keyUsg tr →
    (
      (
        keyUsg.type = "AeadKey" ∧
        AeadPred.Pred keyUsg key nonce msg ad tr
      ) ∨ (
        (key.label tr).CanFlow Label.pub tr.erase
      )
    ) →
    (aeadEnc key nonce msg ad).Invariant tr
:= by
  simp [aeadEnc, Bytes.invariant_pack, AeadEnc.BytesPart.invariants]
  grind [Label.canFlow_trans]

grind_pattern aeadEnc.invariant => (aeadEnc key nonce msg ad).Invariant tr, key.HasUsage keyUsg tr

/-- Port of `bytes_invariant_aead_dec`. -/
public
theorem aeadDec.invariant
  (key nonce msg ad: Bytes) (tr: ProofTrace)
  : key.Invariant tr →
    nonce.Invariant tr →
    msg.Invariant tr →
    ad.Invariant tr →
    match aeadDec key nonce msg ad with
    | none => True
    | some plaintext => (
      plaintext.KnowableBy (key.label tr) tr ∧
      (
        (
          ∀ keyUsg,
            key.HasUsage keyUsg tr →
            keyUsg.type = "AeadKey" →
            AeadPred.Pred keyUsg key nonce plaintext ad tr
        ) ∨ (
          key.Publishable tr
        )
      )
    )
:= by
  intro h_key h_nonce h_msg h_ad
  split
  · trivial
  rename_i plaintext heq
  simp only [aeadDec] at heq
  split at heq
  · rename_i key' nonce' res ad' _
    obtain rfl: msg = ({key := key', nonce := nonce', msg := res, ad := ad'}: AeadEnc.BytesPart.Functor Bytes).pack := by grind
    have := fun usg1 usg2 => Bytes.hasUsage_inj key usg1 usg2 tr
    simp_all [Bytes.KnowableBy, Bytes.Publishable, AeadEnc.BytesPart.invariants]
    grind [Label.canFlow_trans]
  · simp at heq

end Invariants

section AttackerKnowledgeTheorem

variable [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
variable [Bytes.Def] [Bytes.Invariants.Def]
variable [Bytes has% Aead]
variable [AeadPred]
variable [Bytes.Invariants has% Aead]

/-- Port of `aead_enc_preserves_publishability`. -/
public
instance: Bytes.publishable_of_attackerKnows.Part aeadEnc.attackerKnows where
  pf := by
    simp only [aeadEnc.attackerKnows]
    intro out tr h_tr ⟨key, nonce, msg, ad, ⟨ h_out, h_inputs ⟩⟩
    subst h_out
    simp_all [Bytes.Publishable]
    simp [aeadEnc, Bytes.invariant_pack, AeadEnc.BytesPart.invariants]
    grind

/-- Port of `aead_dec_preserves_publishability`. -/
public
instance: Bytes.publishable_of_attackerKnows.Part aeadDec.attackerKnows where
  pf := by
    simp only [aeadDec.attackerKnows]
    intro out tr h_tr ⟨key, nonce, msg, ad, ⟨ h_out, h_inputs ⟩⟩
    simp only [aeadDec] at h_out
    split at h_out
    · rename_i key' nonce' res ad' _
      obtain rfl: msg = ({key := key', nonce := nonce', msg := res, ad := ad'}: AeadEnc.BytesPart.Functor Bytes).pack := by grind
      simp_all [Bytes.Publishable, AeadEnc.BytesPart.invariants]
      grind [Label.canFlow_trans]
    · simp at h_out

end AttackerKnowledgeTheorem
section AttackerKnowledgeTheorem

#combine [Bytes has% Aead] [AeadPred] [Bytes.Invariants has% Aead] into Bytes.publishable_of_attackerKnows.merge from
  aeadEnc,
  aeadDec

end AttackerKnowledgeTheorem

end DySlop.Aead
