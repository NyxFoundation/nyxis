import Lean
import Nyxis.Runtime
import Nyxis.Approved
import Nyxis.ReadSafety
import Nyxis.Internal.PostgresRun
import Nyxis.Internal.PostgresHttp
import Nyxis.Internal.HttpResponse
import Nyxis.Internal.JwksFetch
import Nyxis.Internal.ApprovedServer
import Nyxis.Internal.Receive
import Nyxis.Internal.MigrateCli
import Nyxis.Materials

/-!
# Test.Axioms — checking the axioms the theorems depend on

Checks with `lake build` that the authorization safety theorem `Nyxis.Runtime.authorization_safety` and all theorems
under `Nyxis.*` (row provenance, the application to approved sources, the connection layer's auxiliary theorems) depend
on no axioms other than Lean's standard ones (`propext` / `Classical.choice` / `Quot.sound`). If an unproven hole or a
custom axiom slips in, the build fails (reporting the name of the disallowed axiom). For the main theorem, the output of
`#print axioms` is kept as well.
-/

namespace Test.Axioms

open Lean Elab Command

/-- The allowed axioms. -/
def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `#assert_axioms c` — error if the axioms the constant `c` depends on are not within `allowed`. -/
elab "#assert_axioms " id:ident : command => do
  let n ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo id)
  let axioms ← collectAxioms n
  for a in axioms do
    unless allowed.contains a do
      throwError "{n} depends on a disallowed axiom: {a}"
  logInfo m!"{n} depends on axioms: {axioms.toList}"

/-- `#assert_axioms_under ns` — check `allowed` for every loaded theorem under the namespace `ns` (including private
    theorems). Since the enumeration is not maintained by hand, adding or removing auxiliary theorems never leaves one
    unchecked.
    -/
elab "#assert_axioms_under " ns:ident : command => do
  let env ← getEnv
  let mut count : Nat := 0
  for (n, info) in env.constants.toList do
    let isTheorem := match info with
      | .thmInfo _ => true
      | _ => false
    unless ns.getId.isPrefixOf (privateToUserName n) && isTheorem do continue
    let axioms ← collectAxioms n
    for a in axioms do
      unless allowed.contains a do
        throwError "{n} depends on a disallowed axiom: {a}"
    count := count + 1
  logInfo m!"{count} theorems under {ns.getId} depend only on {allowed}"

-- The main theorem and its application to approved sources. The output of `#print axioms` is kept as well.
#assert_axioms Nyxis.Runtime.authorization_safety
#assert_axioms Nyxis.Approved.authorization_safety
#print axioms Nyxis.Runtime.authorization_safety
#print axioms Nyxis.Approved.authorization_safety

#assert_axioms_under Nyxis

end Test.Axioms
