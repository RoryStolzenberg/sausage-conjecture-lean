import Statement.Identity
import SausageLean

/-!
# The standalone statements, proved

Each theorem below has as its type the standalone statement `Standalone.Challenge.<name>`
(`Statement/Standalone.lean`, Mathlib only) and is proved from the formalization's theorem
`Sausage.<name>` through `StatementIdentity.<name>_same`, which says the two are the same
proposition. Its axioms are those of `Sausage.<name>`: the challenge's `sorry` is never used, only
its type. (`@Eq.mpr` rather than `Eq.mpr`: with the leading `@` the elaborator does not
introduce the statement's implicit binder `{d}` before the proof term is checked.)
-/

namespace StatementSolution

theorem sausage_inequality : type_of% @Standalone.Challenge.sausage_inequality :=
  @Eq.mpr _ _ StatementIdentity.sausage_inequality_same @Sausage.sausage_inequality

theorem sausage_equality_iff : type_of% @Standalone.Challenge.sausage_equality_iff :=
  @Eq.mpr _ _ StatementIdentity.sausage_equality_iff_same @Sausage.sausage_equality_iff

theorem mu_nonneg : type_of% @Standalone.Challenge.mu_nonneg :=
  @Eq.mpr _ _ StatementIdentity.mu_nonneg_same @Sausage.mu_nonneg

theorem local_inequality : type_of% @Standalone.Challenge.local_inequality :=
  @Eq.mpr _ _ StatementIdentity.local_inequality_same @Sausage.local_inequality

end StatementSolution
