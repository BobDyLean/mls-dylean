/-
  Port of the KEM section of `DY.Core.Bytes`.

  The KEM usages `KemKey usg` and `KemNonce usg` are `Usage.kemKey usg` and `Usage.kemNonce usg`
  (see `DySlop.EquationalTheories.Common`).
  DY*'s `has_usage_kem_decap` requires `KemKey? sk_usg` and concludes with `KemKey?.usg sk_usg`;
  here, it takes `ssUsg` with `sk.HasUsage (Usage.kemKey ssUsg) tr`.
-/

module

public import DY.Bytes
public import DY.Trace
public import DY.Misc.Instances
public import DySlop.EquationalTheories.Common

open DY

namespace DySlop.Kem

public
class CanKem (Bytes: Type u) where
  /-- Port of `kem_pk`. -/
  kemPk: (sk: Bytes) → Bytes
  /-- Port of `kem_encap`.
  Note that `KemSecretShared` does not include `pk`,
  this is to model a KEM that does not bind the shared secret to the public key.
  See https://eprint.iacr.org/2023/1933 for more information. -/
  kemEncap: (pk: Bytes) → (nonce: Bytes) → Bytes × Bytes
  /-- Port of `kem_decap`. -/
  kemDecap: (sk: Bytes) → (encap: Bytes) → Option Bytes

export CanKem (kemPk)
export CanKem (kemEncap)
export CanKem (kemDecap)

section Constructors

namespace KemPub

/-- Port of `KemPub`. -/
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

end KemPub

namespace KemEncap

/-- Port of `KemEncap`. -/
public
structure BytesPart.Functor (Bytes: Type) where
  pk: Bytes
  nonce: Bytes

public
instance: ALaCarte.FunctorSizeOf BytesPart.Functor where
  sizeOf | {pk, nonce} => sizeOf pk + sizeOf nonce

public
instance: ALaCarte.Representable BytesPart.Functor where
  CtorId := Unit
  ctors | () => { Data := Unit, nRec := 2 }

  toRepr | {pk, nonce} => {
    id := ()
    data := ()
    as := #v[pk, nonce]
  }
  fromRepr
  | {id, data, as} =>
    let pk := as[0]
    let nonce := as[1]
    { pk, nonce }
  fromRepr_toRepr | {pk, nonce} => by rfl
  toRepr_fromRepr
  | {id, data, as} => by
    simp_all <;> grind
  sizeOf_eq | {pk, nonce} => by simp +arith [ALaCarte.FunctorSizeOf.sizeOf]

public instance: ALaCarte.RepresentableDecidableEq BytesPart.Functor where
public instance: ALaCarte.RepresentableOrd BytesPart.Functor where
public instance: Bytes.Part BytesPart.Functor where

public
def BytesPart.length [Bytes.Def]: Bytes.length.Part BytesPart.Functor :=
  fun _ _ =>
    32

end KemEncap

namespace KemSecretShared

/-- Port of `KemSecretShared`. -/
public
structure BytesPart.Functor (Bytes: Type) where
  nonce: Bytes

public
instance: ALaCarte.FunctorSizeOf BytesPart.Functor where
  sizeOf | {nonce} => sizeOf nonce

public
instance: ALaCarte.Representable BytesPart.Functor where
  CtorId := Unit
  ctors | () => { Data := Unit, nRec := 1 }

  toRepr | {nonce} => {
    id := ()
    data := ()
    as := #v[nonce]
  }
  fromRepr
  | {id, data, as} =>
    let nonce := as[0]
    { nonce }
  fromRepr_toRepr | {nonce} => by rfl
  toRepr_fromRepr
  | {id, data, as} => by
    simp_all <;> grind
  sizeOf_eq | {nonce} => by simp +arith [ALaCarte.FunctorSizeOf.sizeOf]

public instance: ALaCarte.RepresentableDecidableEq BytesPart.Functor where
public instance: ALaCarte.RepresentableOrd BytesPart.Functor where
public instance: Bytes.Part BytesPart.Functor where

public
def BytesPart.length [Bytes.Def]: Bytes.length.Part BytesPart.Functor :=
  fun _ _ =>
    32

end KemSecretShared

#combine into Bytes, Bytes.length from
  KemPub,
  KemEncap,
  KemSecretShared

variable [Bytes.Def] [Bytes has% Kem]

public abbrev KemPub.BytesPart.Functor.pack (x: KemPub.BytesPart.Functor Bytes) := BytesView.pack x
public abbrev KemEncap.BytesPart.Functor.pack (x: KemEncap.BytesPart.Functor Bytes) := BytesView.pack x
public abbrev KemSecretShared.BytesPart.Functor.pack (x: KemSecretShared.BytesPart.Functor Bytes) := BytesView.pack x

public
instance: CanKem Bytes where
  kemPk sk :=
    ({sk}: KemPub.BytesPart.Functor Bytes).pack

  kemEncap pk nonce :=
    (({pk, nonce}: KemEncap.BytesPart.Functor Bytes).pack, ({nonce}: KemSecretShared.BytesPart.Functor Bytes).pack)

  kemDecap sk encap :=
    match encap.view? KemEncap.BytesPart.Functor with
    | some { pk, nonce } =>
      match pk.view? KemPub.BytesPart.Functor with
      | some { sk := sk' } =>
        if sk = sk' then
          some ({nonce}: KemSecretShared.BytesPart.Functor Bytes).pack
        else
          none
      | none => none
    | none => none

/-- Port of `kem_decap_encap`. -/
public
theorem kem_decap_encap
  (sk nonce: Bytes)
  : kemDecap sk (kemEncap (kemPk sk) nonce).1 = some (kemEncap (kemPk sk) nonce).2
:= by
  simp only [kemDecap, kemEncap, kemPk]
  grind

@[simp]
public
theorem length_kemPk
  [Bytes.length.Def] [Bytes.length has% Kem]
  (sk: Bytes)
  : Bytes.length (kemPk sk) = 32
:= by
  simp only [kemPk]
  grind [KemPub.BytesPart.length]

@[simp]
public
theorem length_kemEncap
  [Bytes.length.Def] [Bytes.length has% Kem]
  (pk nonce: Bytes)
  : Bytes.length (kemEncap pk nonce).1 = 32 ∧
    Bytes.length (kemEncap pk nonce).2 = 32
:= by
  simp only [kemEncap]
  grind [KemEncap.BytesPart.length, KemSecretShared.BytesPart.length]

end Constructors

section AttackerKnowledge

public
def kemPk.attackerKnows [Bytes.Def] [Bytes has% Kem]: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred p out :=
    ∃ sk,
      out = kemPk sk ∧
      p sk

public
def kemEncapLeft.attackerKnows [Bytes.Def] [Bytes has% Kem]: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred p out :=
    ∃ pk nonce rhs,
      (out, rhs) = kemEncap pk nonce ∧
      p pk ∧
      p nonce

public
def kemEncapRight.attackerKnows [Bytes.Def] [Bytes has% Kem]: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred p out :=
    ∃ pk nonce lhs,
      (lhs, out) = kemEncap pk nonce ∧
      p pk ∧
      p nonce

public
def kemDecap.attackerKnows [Bytes.Def] [Bytes has% Kem]: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred p out :=
    ∃ sk encap,
      some out = kemDecap sk encap ∧
      p sk ∧
      p encap

#combine [Bytes has% Kem] into Bytes.AttackerKnows.merge from
  kemPk,
  kemEncapLeft,
  kemEncapRight,
  kemDecap

variable [Bytes.Def] [Bytes has% Kem]
variable [ExecTrace.Def] [Trace.BaseAttackerKnows.Def]
variable [Bytes.AttackerKnows.Def] [Bytes.AttackerKnows has% Kem]

public
theorem attackerKnows_kemPk
  (sk: Bytes) (tr: ExecTrace)
  : sk.AttackerKnows tr →
    (kemPk sk).AttackerKnows tr
:= by
  intro h_sk
  apply Bytes.AttackerKnows.of_operation kemPk.attackerKnows
  simp only [kemPk.attackerKnows]
  grind

public
theorem attackerKnows_kemEncap
  (pk nonce: Bytes) (tr: ExecTrace)
  : pk.AttackerKnows tr →
    nonce.AttackerKnows tr →
    (kemEncap pk nonce).1.AttackerKnows tr ∧
    (kemEncap pk nonce).2.AttackerKnows tr
:= by
  intro h_pk h_nonce
  constructor
  · apply Bytes.AttackerKnows.of_operation kemEncapLeft.attackerKnows
    simp only [kemEncapLeft.attackerKnows]
    exact ⟨pk, nonce, (kemEncap pk nonce).2, rfl, h_pk, h_nonce⟩
  · apply Bytes.AttackerKnows.of_operation kemEncapRight.attackerKnows
    simp only [kemEncapRight.attackerKnows]
    exact ⟨pk, nonce, (kemEncap pk nonce).1, rfl, h_pk, h_nonce⟩

public
theorem attackerKnows_kemDecap
  (sk encap: Bytes) (tr: ExecTrace)
  : sk.AttackerKnows tr →
    encap.AttackerKnows tr →
    match kemDecap sk encap with
    | none => True
    | some ss => ss.AttackerKnows tr
:= by
  intro h_sk h_encap
  split
  · trivial
  apply Bytes.AttackerKnows.of_operation kemDecap.attackerKnows
  simp only [kemDecap.attackerKnows]
  grind

end AttackerKnowledge

section Invariants

section Definition

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def]

public
def KemPub.BytesPart.invariants: Bytes.Invariants.Part KemPub.BytesPart.Functor where
  WellFormed := fun {sk := sk} rec tr =>
    (rec sk) tr

  usage := fun {sk := _} _rec _tr =>
    Usage.nothing

  label := fun {sk := _} _rec _tr =>
    Label.pub

  Invariant := fun {sk := sk} rec tr =>
    (rec sk) tr

public
theorem KemPub.BytesPart.invariantsLawful [Bytes.Invariants.Def]: Bytes.Invariants.Part.Lawful KemPub.BytesPart.invariants where

end Definition

section KemPkLemmas

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes has% Kem]
variable [Bytes.Invariants.Def] [Bytes.Invariants has% KemPub]

/-- Port of `bytes_well_formed_kem_pk`. -/
@[simp]
public
theorem kemPk.wellFormed
  (sk: Bytes) (tr: ProofTrace)
  : (kemPk sk).WellFormed tr = sk.WellFormed tr
:= by
  simp [kemPk, Bytes.wellFormed_pack, KemPub.BytesPart.invariants]

/-- Port of `get_label_kem_pk`. -/
@[simp]
public
theorem kemPk.label
  (sk: Bytes) (tr: ProofTrace)
  : (kemPk sk).label tr = Label.pub
:= by
  simp [kemPk, Bytes.label_pack, KemPub.BytesPart.invariants]

/-- Port of `bytes_invariant_kem_pk`. -/
@[simp]
public
theorem kemPk.invariant
  (sk: Bytes) (tr: ProofTrace)
  : (kemPk sk).Invariant tr = sk.Invariant tr
:= by
  simp [kemPk, Bytes.invariant_pack, KemPub.BytesPart.invariants]

end KemPkLemmas

end Invariants

-- Temporarily close the namespace to define `Bytes.kemSkLabel` and `Bytes.KemSkHasUsage`
end DySlop.Kem

section ExtractKemSk

variable [Bytes.Def] [Bytes has% DySlop.Kem]

/-- Port of `extract_kem_sk`. -/
public
noncomputable
def DySlop.Kem.extractKemSk (pk: Bytes): Option Bytes :=
  match pk.view? DySlop.Kem.KemPub.BytesPart.Functor with
  | some { sk } =>
    some sk
  | none => none

theorem DySlop.Kem.kemPk_extractKemSk (b: Bytes):
  match extractKemSk b with
  | none => True
  | some sk => b = DySlop.Kem.kemPk sk
:= by
  simp [extractKemSk, DySlop.Kem.kemPk]
  grind

variable [ExecTrace.Def] [ProofTrace.Def]

/-- Port of `extract_kem_sk_preserves_well_formedness`. -/
theorem DySlop.Kem.extractKemSk.preserves_WellFormed
  [Bytes.Invariants.Def] [Bytes.Invariants has% DySlop.Kem.KemPub]
: ExtractPreservesWellFormed extractKemSk
:= by
  simp [ExtractPreservesWellFormed]
  grind [DySlop.Kem.kemPk_extractKemSk, DySlop.Kem.kemPk.wellFormed]

/-- Port of `get_kem_sk_label`. -/
@[expose]
public
noncomputable
def DY.Bytes.kemSkLabel
  [Bytes.label.Def]
  (pk: Bytes) (tr: ProofTrace): Label
:=
  Bytes.xxxLabel DySlop.Kem.extractKemSk pk tr

/-- Port of `get_kem_sk_label_kem_pk`. -/
public
theorem DY.Bytes.kemSkLabel_kemPk
  [Bytes.label.Def]
  (sk: Bytes) (tr: ProofTrace)
  : (DySlop.Kem.kemPk sk).kemSkLabel tr = sk.label tr
:= by
  simp [Bytes.kemSkLabel, Bytes.xxxLabel, DySlop.Kem.extractKemSk, DySlop.Kem.kemPk]
  grind

grind_pattern DY.Bytes.kemSkLabel_kemPk => (DySlop.Kem.kemPk sk).kemSkLabel tr

public
theorem DY.Bytes.kemSkLabel.mono
  [Bytes.Invariants.Def] [Bytes.Invariants has% DySlop.Kem.KemPub]
  [Bytes.label.mono.Proof]
  (b: Bytes) (tr1 tr2: ProofTrace)
  : b.WellFormed tr1 →
    tr1 ≤ tr2 →
    b.kemSkLabel tr1 = b.kemSkLabel tr2
:= by
  simp only [Bytes.kemSkLabel]
  apply Bytes.xxxLabel.mono DySlop.Kem.extractKemSk DySlop.Kem.extractKemSk.preserves_WellFormed

grind_pattern DY.Bytes.kemSkLabel.mono => tr1 ≤ tr2, b.kemSkLabel tr1

public
theorem DY.Bytes.kemSkLabel.mono_fast
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [Bytes.Invariants has% DySlop.Kem.KemPub]
  (b: Bytes) (tr1 tr2: ProofTrace)
  : b.Invariant tr1 →
    tr1 ≤ tr2 →
    b.kemSkLabel tr1 = b.kemSkLabel tr2
:= by grind

grind_pattern [grind_mono] DY.Bytes.kemSkLabel.mono_fast => tr1 ≤ tr2, b.kemSkLabel tr1

/-- Port of `has_kem_sk_usage`. -/
@[expose]
public
def DY.Bytes.KemSkHasUsage
  [Bytes.usage.Def] [Bytes.label.Def]
  (pk: Bytes) (usg: Usage) (tr: ProofTrace): Prop
:=
  Bytes.XXXHasUsage DySlop.Kem.extractKemSk pk usg tr

/-- Port of `has_kem_sk_usage_kem_pk`. -/
public
theorem DY.Bytes.kemSkHasUsage_kemPk
  [Bytes.usage.Def] [Bytes.label.Def]
  (sk: Bytes) (usg: Usage) (tr: ProofTrace)
  : (DySlop.Kem.kemPk sk).KemSkHasUsage usg tr = sk.HasUsage usg tr
:= by
  simp [Bytes.KemSkHasUsage, Bytes.XXXHasUsage, DySlop.Kem.extractKemSk, DySlop.Kem.kemPk]
  grind

grind_pattern DY.Bytes.kemSkHasUsage_kemPk => (DySlop.Kem.kemPk sk).KemSkHasUsage usg tr

public
theorem DY.Bytes.KemSkHasUsage.mono
  [Bytes.Invariants.Def] [Bytes.Invariants has% DySlop.Kem.KemPub]
  [Bytes.usage.mono.Proof] [Bytes.label.mono.Proof]
  (b: Bytes) (usg: Usage) (tr1 tr2: ProofTrace)
  : b.WellFormed tr1 →
    tr1 ≤ tr2 →
    b.KemSkHasUsage usg tr1 →
    b.KemSkHasUsage usg tr2
:= by
  simp only [Bytes.KemSkHasUsage]
  apply Bytes.XXXHasUsage.mono DySlop.Kem.extractKemSk DySlop.Kem.extractKemSk.preserves_WellFormed

grind_pattern DY.Bytes.KemSkHasUsage.mono => tr1 ≤ tr2, b.KemSkHasUsage usg tr1

public
theorem DY.Bytes.KemSkHasUsage.mono_fast
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [Bytes.Invariants has% DySlop.Kem.KemPub]
  (b: Bytes) (usg: Usage) (tr1 tr2: ProofTrace)
  : b.Invariant tr1 →
    tr1 ≤ tr2 →
    b.KemSkHasUsage usg tr1 →
    b.KemSkHasUsage usg tr2
:= by grind

grind_pattern [grind_mono] DY.Bytes.KemSkHasUsage.mono_fast => tr1 ≤ tr2, b.KemSkHasUsage usg tr1

end ExtractKemSk

namespace DySlop.Kem

section Invariants

section Definition

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def]

public
def KemEncap.BytesPart.invariants [Bytes has% Kem]: Bytes.Invariants.Part KemEncap.BytesPart.Functor where
  WellFormed := fun {pk, nonce} rec tr =>
    (rec pk) tr ∧
    (rec nonce) tr

  usage := fun {pk := _, nonce := _} _rec _tr =>
    Usage.nothing

  label := fun {pk := _, nonce := _} _rec _tr =>
    Label.pub

  Invariant := fun {pk, nonce} rec tr =>
    (rec pk) tr ∧
    (rec nonce) tr ∧
    (
      (
        -- Honest case:
        -- nonce is knowable by the holder of pk
        -- (because the nonce roughly corresponds to the shared secret)
        (nonce.label tr).CanFlow (pk.kemSkLabel tr) tr.erase ∧
        -- nonce and pk agree on the usage of the shared secret
        -- (this is because this KEM model does not bind the public key to the shared secret)
        ∃ ssUsg,
          pk.KemSkHasUsage (Usage.kemKey ssUsg) tr ∧
          nonce.HasUsage (Usage.kemNonce ssUsg) tr
      ) ∨ (
        -- Attacker case:
        -- the attacker knows the nonce
        (nonce.label tr).CanFlow Label.pub tr.erase
      )
    )

public
theorem KemEncap.BytesPart.invariantsLawful [Bytes has% Kem] [Bytes.Invariants.Def] [Bytes.Invariants has% KemPub]: Bytes.Invariants.Part.Lawful KemEncap.BytesPart.invariants where

public
def KemSecretShared.BytesPart.invariants: Bytes.Invariants.Part KemSecretShared.BytesPart.Functor where
  WellFormed := fun {nonce := nonce} rec tr =>
    (rec nonce) tr

  usage := fun {nonce := nonce} rec tr =>
    match ((rec nonce) tr).kemNonce? with
    | some usg => usg
    | none => Usage.nothing

  label := fun {nonce := nonce} rec tr =>
    (rec nonce) tr

  Invariant := fun {nonce := nonce} rec tr =>
    (rec nonce) tr

public
theorem KemSecretShared.BytesPart.invariantsLawful [Bytes.Invariants.Def]: Bytes.Invariants.Part.Lawful KemSecretShared.BytesPart.invariants where

end Definition

#combine [Bytes has% Kem] into
  Bytes.Invariants,
  Bytes.Invariants.Lawful [Bytes.Invariants has% KemPub]
from
  KemPub,
  KemEncap,
  KemSecretShared

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes has% Kem]
variable [Bytes.Invariants.Def] [Bytes.Invariants has% Kem]

/-- Port of `bytes_well_formed_kem_encap`. -/
public
theorem kemEncap.wellFormed
  (pk nonce: Bytes) (tr: ProofTrace)
  : (kemEncap pk nonce).1.WellFormed tr = (pk.WellFormed tr ∧ nonce.WellFormed tr) ∧
    (kemEncap pk nonce).2.WellFormed tr = nonce.WellFormed tr
:= by
  simp [kemEncap, Bytes.wellFormed_pack, KemEncap.BytesPart.invariants, KemSecretShared.BytesPart.invariants]

/-- Port of `bytes_well_formed_kem_decap`. -/
public
theorem kemDecap.wellFormed
  (sk encap: Bytes) (tr: ProofTrace)
  : match kemDecap sk encap with
    | none => True
    | some ss => encap.WellFormed tr = (sk.WellFormed tr ∧ ss.WellFormed tr)
:= by
  split
  · trivial
  rename_i ss heq
  simp only [kemDecap] at heq
  split at heq
  · rename_i pk nonce _
    obtain rfl: encap = ({pk, nonce}: KemEncap.BytesPart.Functor Bytes).pack := by grind
    split at heq
    · rename_i sk' _
      obtain rfl: pk = ({sk := sk'}: KemPub.BytesPart.Functor Bytes).pack := by grind
      split at heq
      · rename_i h_sk'
        subst h_sk'
        cases heq
        simp [KemEncap.BytesPart.invariants, KemSecretShared.BytesPart.invariants, KemPub.BytesPart.invariants]
      · simp at heq
    · simp at heq
  · simp at heq

/-- Port of `bytes_invariant_kem_encap`. -/
public
theorem kemEncap.invariant
  (pk nonce: Bytes) (usg: Usage) (tr: ProofTrace)
  : pk.Invariant tr →
    nonce.Invariant tr →
    nonce.HasUsage (Usage.kemNonce usg) tr →
    (
      (
        pk.KemSkHasUsage (Usage.kemKey usg) tr ∧
        (nonce.label tr).CanFlow (pk.kemSkLabel tr) tr.erase
      ) ∨ (
        (nonce.label tr).CanFlow Label.pub tr.erase
      )
    ) →
    (kemEncap pk nonce).1.Publishable tr ∧
    (kemEncap pk nonce).2.Invariant tr ∧
    (kemEncap pk nonce).2.label tr = nonce.label tr ∧
    (kemEncap pk nonce).2.HasUsage usg tr
:= by
  simp [kemEncap, Bytes.Publishable, Bytes.HasUsage, KemEncap.BytesPart.invariants, KemSecretShared.BytesPart.invariants]
  grind

grind_pattern kemEncap.invariant => kemEncap pk nonce, nonce.HasUsage (Usage.kemNonce usg) tr

/-- Port of `has_usage_kem_decap`. -/
public
theorem kemDecap.hasUsage
  (sk: Bytes) (ssUsg: Usage) (encap: Bytes) (tr: ProofTrace)
  : sk.Invariant tr →
    encap.Invariant tr →
    sk.HasUsage (Usage.kemKey ssUsg) tr →
    match kemDecap sk encap with
    | none => True
    | some ss => ss.HasUsage ssUsg tr
:= by
  intro h_sk h_encap h_usg
  split
  · trivial
  rename_i ss heq
  simp only [kemDecap] at heq
  split at heq
  · rename_i pk nonce _
    obtain rfl: encap = ({pk, nonce}: KemEncap.BytesPart.Functor Bytes).pack := by grind
    split at heq
    · rename_i sk' _
      obtain rfl: pk = ({sk := sk'}: KemPub.BytesPart.Functor Bytes).pack := by grind
      split at heq
      · rename_i h_sk'
        subst h_sk'
        cases heq
        have := Bytes.hasUsage_inj sk (Usage.kemKey ssUsg)
        simp_all [Bytes.HasUsage, KemEncap.BytesPart.invariants, KemSecretShared.BytesPart.invariants, KemPub.BytesPart.invariants, Bytes.kemSkLabel, Bytes.KemSkHasUsage, Bytes.xxxLabel, Bytes.XXXHasUsage, extractKemSk]
        grind [Label.canFlow_trans]
      · simp at heq
    · simp at heq
  · simp at heq

grind_pattern kemDecap.hasUsage => kemDecap sk encap, sk.HasUsage (Usage.kemKey ssUsg) tr

/-- Port of `bytes_invariant_kem_decap`. -/
public
theorem kemDecap.invariant
  (sk encap: Bytes) (tr: ProofTrace)
  : sk.Invariant tr →
    encap.Invariant tr →
    match kemDecap sk encap with
    | none => True
    | some ss => ss.KnowableBy (sk.label tr) tr
:= by
  intro h_sk h_encap
  split
  · trivial
  rename_i ss heq
  simp only [kemDecap] at heq
  split at heq
  · rename_i pk nonce _
    obtain rfl: encap = ({pk, nonce}: KemEncap.BytesPart.Functor Bytes).pack := by grind
    split at heq
    · rename_i sk' _
      obtain rfl: pk = ({sk := sk'}: KemPub.BytesPart.Functor Bytes).pack := by grind
      split at heq
      · rename_i h_sk'
        subst h_sk'
        cases heq
        simp_all [Bytes.KnowableBy, KemEncap.BytesPart.invariants, KemSecretShared.BytesPart.invariants, KemPub.BytesPart.invariants, Bytes.kemSkLabel, Bytes.KemSkHasUsage, Bytes.xxxLabel, Bytes.XXXHasUsage, extractKemSk]
        grind [Label.canFlow_trans]
      · simp at heq
    · simp at heq
  · simp at heq

grind_pattern kemDecap.invariant => kemDecap sk encap, encap.Invariant tr

end Invariants

section AttackerKnowledgeTheorem

variable [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
variable [Bytes.Def] [Bytes.Invariants.Def]
variable [Bytes has% Kem]
variable [Bytes.Invariants has% Kem]

/-- Port of `kem_pk_preserves_publishability`. -/
public
instance: Bytes.publishable_of_attackerKnows.Part kemPk.attackerKnows where
  pf := by
    simp only [kemPk.attackerKnows]
    intro out tr h_tr ⟨sk, ⟨ h_out, h_sk ⟩⟩
    subst h_out
    simp_all [Bytes.Publishable]
    grind

/-- Port of `kem_encap_preserves_publishability` (encapsulation). -/
public
instance: Bytes.publishable_of_attackerKnows.Part kemEncapLeft.attackerKnows where
  pf := by
    simp only [kemEncapLeft.attackerKnows]
    intro out tr h_tr ⟨pk, nonce, rhs, ⟨ h_out, h_pk, h_nonce ⟩⟩
    simp only [kemEncap, Prod.mk.injEq] at h_out
    obtain ⟨rfl, -⟩ := h_out
    simp_all [Bytes.Publishable, KemEncap.BytesPart.invariants]
    grind

/-- Port of `kem_encap_preserves_publishability` (shared secret). -/
public
instance: Bytes.publishable_of_attackerKnows.Part kemEncapRight.attackerKnows where
  pf := by
    simp only [kemEncapRight.attackerKnows]
    intro out tr h_tr ⟨pk, nonce, lhs, ⟨ h_out, h_pk, h_nonce ⟩⟩
    simp only [kemEncap, Prod.mk.injEq] at h_out
    obtain ⟨-, rfl⟩ := h_out
    simp_all [Bytes.Publishable, KemSecretShared.BytesPart.invariants]

/-- Port of `kem_decap_preserves_publishability`. -/
public
instance: Bytes.publishable_of_attackerKnows.Part kemDecap.attackerKnows where
  pf := by
    simp only [kemDecap.attackerKnows]
    intro out tr h_tr ⟨sk, encap, ⟨ h_out, h_sk, h_encap ⟩⟩
    simp only [kemDecap] at h_out
    split at h_out
    · rename_i pk nonce _
      obtain rfl: encap = ({pk, nonce}: KemEncap.BytesPart.Functor Bytes).pack := by grind
      split at h_out
      · rename_i sk' _
        obtain rfl: pk = ({sk := sk'}: KemPub.BytesPart.Functor Bytes).pack := by grind
        split at h_out
        · rename_i h_sk'
          subst h_sk'
          cases h_out
          simp_all [Bytes.Publishable, KemEncap.BytesPart.invariants, KemSecretShared.BytesPart.invariants, KemPub.BytesPart.invariants, Bytes.kemSkLabel, Bytes.KemSkHasUsage, Bytes.xxxLabel, Bytes.XXXHasUsage, extractKemSk]
          grind [Label.canFlow_trans]
        · simp at h_out
      · simp at h_out
    · simp at h_out

end AttackerKnowledgeTheorem
section AttackerKnowledgeTheorem

#combine [Bytes has% Kem] [Bytes.Invariants has% Kem] into Bytes.publishable_of_attackerKnows.merge from
  kemPk,
  kemEncapLeft,
  kemEncapRight,
  kemDecap

end AttackerKnowledgeTheorem

end DySlop.Kem
