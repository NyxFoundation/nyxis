import Nyxis.Build
import Nyxis.Runtime

/-! Approved sources owned by the sample application. Startup accepts only their router.
Parsing/embedding is trusted build code (Assumptions 1 and 3); the following equalities and specialization
are kernel checked. These statements do not prove HTTP/JWT/SQL refinement or noninterference.
-/
open Nyxis

namespace BulletinBoard.Approved

nyxis_approved sources from "../schema.cedarschema" and "../policies.cedar"

abbrev schema := sources.schema
abbrev policies := sources.policies

/-- The application supplies only a router. Authorization inputs come from the fixed sources. -/
def app (router : Http.Router) : Runtime.App := sources.app router

theorem app_schema (router : Http.Router) : (app router).schema = schema := rfl
theorem app_policies (router : Http.Router) : (app router).policies = policies := rfl

/-- Plain-language reading: for any typed router, initial Store and sequence of authenticated requests, every operation
issued by the App built from the fixed approved source matches the request's principal and server-generated values (the
current time and unique ID nyxis determined per request), and lies within that source's authorization scope. The state
transitions are coherent with that sequence of operations. Every (primary key, row) pair passed to a handler (for a
successful read, the call's primary key and its row; for a list, each returned pair) is the row that a read of that
primary key, issued by the same request and authorized by that source, points to in the immediately preceding state. A
list's count and returned rows are determined only by the rows of the target table in the state at decision time that
match the query's filter and are permitted to that principal by that source (the candidates) (the count is the number of
candidates; the returned rows are the candidates ordered and paged; `Runtime.ListResult`). The action that judged each
operation is either that of the handler's call or a cascading-delete action declared by that source (deletion of rows of
the declared table; `Authz.ActionOrigin`). Every recorded external effect (issuing a signed URL for an attachment;
sending mail; an external API call; this source declares none, so no record arises) is, for the request's principal and
generated values, permitted on the target row by an action for which that source declares the effect, its content is
what nyxis determined (`Authz.ExternalAuthorized`), and every signed URL passed to a handler has a record of that call.
The content of every recorded call is determined only by that source's declaration, the target row and the proposed
values (`Authz.CallRecorded`), and every external API response passed to a handler has a record of that call. This
application declares no periodic jobs (`jobs = []`). Internal fetches before authorization, the whole raw HTTP response,
and the contents of URLs or responses are not part of this conclusion.
Formally, the conclusion is `Runtime.AuthorizationSafety` for that App: its nine fields are the properties (1)–(9) of
the main theorem, each stated next to its reading, and the App's schema and policies are this source's
(`app_schema` / `app_policies`).
-/
theorem authorization_safety (router : Http.Router) (store : Db.Store)
    (requests : List Runtime.AuthenticatedRequest) :
    Runtime.AuthorizationSafety (app router) store requests :=
  Nyxis.Approved.authorization_safety sources router [] store requests

end BulletinBoard.Approved
