import Lake
open Lake DSL

package lambda_all

@[default_target]
lean_lib LambdaAll where
  globs := #[.one `LambdaAll, .one `LambdaAll2, .one `KidaPeak, .one `S4Factorize]
