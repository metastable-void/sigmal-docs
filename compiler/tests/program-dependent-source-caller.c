// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#ifdef SIGMAL_PROOF_OUTPUT
#include <stdio.h>
#endif
#include <string.h>

extern int dependentSourceCheck(const uint8_t *, size_t, uint32_t, uint8_t *,
                                size_t, size_t *, uint64_t *, size_t);
extern int dependentProof(const uint8_t *, size_t, uint32_t, uint8_t *, size_t,
                          size_t *, uint64_t *, size_t);

#define SOURCE_SCRATCH_WORDS 4194304
static uint64_t source_scratch[SOURCE_SCRATCH_WORDS + 1];
static uint64_t proof_scratch[1048577];
static const char identity_source[] =
    "\\ (A : $ { 0 }) (x : A) -> A = x";
static const char bool_match_source[] =
    "Bool = .bool; \\ (b : Bool) -> Bool = "
    "^ b { False => Bool.True; True => Bool.False; }";
static const char bool_reduction_source[] =
    "Bool = .bool; T = \\ (b : Bool) -> $ { 0 } = "
    "^ b { True => Bool -> Bool; False => Bool; }; "
    "\\ (x : T Bool.False) -> Bool = x";
static const char record_projection_source[] =
    "R = &{ A : $ { 0 }; item : A; }; "
    "\\ (p : R) -> p.A = p.item";
static const char record_shadow_source[] =
    "A = $ { 0 }; R = &{ A : $ { 0 }; item : A; }; "
    "\\ (p : R) -> p.A = p.item";
static const char record_value_source[] =
    "Nat = .nat; p = &{ x = 3; y = x; }; p.y";
static const char record_value_lambda_source[] =
    "Nat = .nat; \\ (n : Nat) -> &{ x : Nat; y : Nat; } = "
    "&{ x = n; y = x; }";
static const char record_value_open_source[] =
    "\\ (T : $ { 0 }) (a : T) -> "
    "&{ x : T; y : T; z : T; } = &{ x = a; y = x; z = a; }";
static const char record_call_goal_source[] =
    "U8 = .b; List = .l; R = &{ x : U8; }; "
    "f = \\ (r : R) -> U8 = r.x; f (&{ x = 7; })";
static const char record_local_goal_source[] =
    "U8 = .b; List = .l; R = &{ x : U8; }; "
    "f = \\ (r : R) -> U8 = r.x; { y = f (&{ x = 7; }); y }";
static const char shifted_source[] =
    "\\ (B : $ { 0 }) -> $ { 1 } = $ { 0 } -> B";
static const char interior_source[] =
    "\\ (A : $ { 0 }) (f : A -> A) (x : A) -> A = f x";
static const char result_arrow_source[] =
    "\\ (A : $ { 0 }) -> A -> A = \\ (x : A) -> A = x";
static const char definition_source[] =
    "id = \\ (A : $ { 0 }) (x : A) -> A = x; id";
static const char applied_definition_source[] =
    "id = \\ (A : $ { 0 }) (x : A) -> A = x; "
    "\\ (B : $ { 0 }) (b : B) -> B = id B b";
static const char aliases_source[] =
    "id = \\ (A : $ { 0 }) (x : A) -> A = x; a = id; b = a; b";
static const char levels_source[] =
    "T = $ { 0 }; U = $ { 1 }; \\ (A : U) -> U = T";
static const char empty_definition_source[] = "T = $ { 0 };";
static const char named_codomain_source[] =
    "T = $ { 0 }; F = \\ (A : T) -> $ { 1 } = A -> T; F";
static const char nat_definition_source[] =
    "Nat = .nat; n = 5; \\ (x : Nat) -> Nat = n";
static const char local_block_source[] =
    "Nat=.nat; f=\\ (n:Nat)->Nat={k=Nat.S n;j=Nat.S k;j};f 1";
static const char byte_source[] =
    "U8=.b;List=.l;Bytes=List U8;nil=List.Nil U8;"
    "cons=List.Cons U8;"
    "error=\\ (code:U8)->Bytes=cons code nil;"
    "seven=cons 7 nil;Flag = #{No;Yes;};error 255";
static const char three_key_source[] =
    "U8=.b;List=.l;Nat=.n;Bytes=List U8;"
    "length=\\ (xs:Bytes)->Nat= ^ xs {Nil=>Nat.Zero;"
    "Cons h t=>Nat.S (length t);};"
    "length";
static const char enum_fields_exe_source[] =
    "U8=.b;List=.l;Nat=.n;"
    "Row = #{ Apply; Name (a : Nat) (b : Nat); };"
    "pick = \\ (r : Row) -> Nat = ^ r { Apply => 0; Name a b => b; };"
    "\\ (bytes : List U8) -> Nat = pick (Row.Name 3 5)";
static const char enum_byte_field_source[] =
    "U8=.b;List=.l;Nat=.n;"
    "Row = #{ Byte (value : U8); };"
    "pick = \\ (r : Row) -> U8 = ^ r { Byte v => v; };"
    "pick (Row.Byte 7)";
static const char enum_mixed_fields_source[] =
    "U8=.b;List=.l;Nat=.n;"
    "Row = #{ Pair (tag : U8) (value : Nat); };"
    "pick = \\ (r : Row) -> Nat = ^ r { Pair tag value => value; };"
    "pick (Row.Pair 7 3)";
static const char shadowed_name[] =
    "A = $ { 1 }; \\ (A : $ { 0 }) (x : A) -> A = x";
static const char final_application_source[] =
    "Nat = .nat; id = \\ (A : $ { 0 }) (x : A) -> A = x; id Nat 5";
static const char applied_body_source[] =
    "Nat = .nat; id = \\ (A : $ { 0 }) (x : A) -> A = x; "
    "y = id Nat 5; y";
static const char enum_left_source[] =
    "Choice = #{ Left; Right; }; Choice.Left";
static const char enum_right_source[] =
    "Choice = #{ Left; Right; }; Choice.Right";
static const char enum_three_source[] =
    "Choice = #{ One; Two; Three; }; Choice.Three";
static const char enum_alias_source[] =
    "A = #{ Left; Right; }; B = #{ Right; Left; }; "
    "id = \\ (x : A) -> A = x; id B.Left";
static const char enum_match_zero_source[] =
    "Nat=.nat;E = #{Zero;One;};pick=\\ (e:E)->Nat= "
    "^ e {Zero=>0;One=>1;};pick E.One";
static const char enum_match_swapped_source[] =
    "Nat=.nat;E = #{Right;Left;};pick=\\ (e:E)->Nat= "
    "^ e {Right=>2;Left=>1;};pick E.Left";
static const char enum_match_lambda_source[] =
    "Nat=.nat;E = #{A;B;};pick=\\ (e:E)->Nat->Nat= "
    "^ e {A=>\\ (x:Nat)->Nat=x;"
    "B=>\\ (x:Nat)->Nat=3;};(pick E.B) 5";
static const char enum_match_open_source[] =
    "Nat=.nat;E = #{A;B;};\\ (e:E)->Nat= "
    "^ e {B=>1;A=>2;}";
static const char enum_match_recursive_source[] =
    "Nat=.nat;E = #{A;B;};f=\\ (e:E)(n:Nat)->Nat= "
    "^ n {Zero=>0;S k=> ^ e {A=>f e k;B=>0;};};f E.A 2";
static const char enum_match_one_source[] =
    "Nat=.nat;E = #{Only;};pick=\\ (e:E)->Nat= "
    "^ e {Only=>3;};pick E.Only";
static const char enum_match_three_source[] =
    "Nat=.nat;E = #{C;A;B;};pick=\\ (e:E)->Nat= "
    "^ e {B=>2;C=>3;A=>1;};pick E.C";
static const char enum_match_three_type_source[] =
    "Nat=.nat;E = #{C;A;B;};T=\\ (e:E) -> $ { 0 } = "
    "^ e {B=>E;C=>Nat;A=>Nat->Nat;};"
    "\\ (x:T E.C)->Nat=x";
static const char enum_match_three_recursive_source[] =
    "Nat=.nat;E = #{A;B;C;};f=\\ (e:E)(n:Nat)->Nat= "
    "^ n {Zero=>0;S k=> ^ e {A=>f e k;B=>1;C=>f e k;};};"
    "f E.C 2";
static const char enum_match_four_source[] =
    "Nat=.nat;E = #{D;B;A;C;};T=\\ (e:E) -> $ { 0 } = "
    "^ e {C=>Nat;A=>Nat->Nat;D=>E->Nat;B=>E;};"
    "a=\\ (f:T E.A)(n:Nat)->Nat=f n;"
    "b=\\ (x:T E.B)->E=x;"
    "c=\\ (x:T E.C)->Nat=x;"
    "d=\\ (f:T E.D)(e:E)->Nat=f e;d";
static const char nat_match_base_lambda_source[] =
    "Nat=.nat;f=\\ (n:Nat)->Nat->Nat= "
    "^ n {Zero=>\\ (x:Nat)->Nat=x;"
    "S k=>\\ (x:Nat)->Nat=x;};f 0 5";
static const char enum_list_source[] =
    "List = .list; Choice = #{ Left; Right; }; "
    "List.Cons Choice Choice.Left (List.Nil Choice)";
static const char enum_fields_source[] =
    "Nat=.nat;Row = #{ Apply; Name (first : Nat) (second : Nat); };"
    "Row.Name 3 5";
static const char recursive_enum_source[] =
    "Tree = #{ End; Node(child : Tree); };"
    "Tree.Node (Tree.Node Tree.End)";
static const char recursive_enum_asymmetric_source[] =
    "Nat=.nat;Other = #{ X; };"
    "Tree = #{ End; Node(value : Nat) (child : Tree); };"
    "Tree.Node 7 Tree.End";
static const char recursive_enum_match_source[] =
    "Tree = #{ End; Node(child : Tree); };"
    "pred = \\ (t : Tree) -> Tree = ^ t {"
    "End => Tree.End; Node child => child; };"
    "pred (Tree.Node (Tree.Node Tree.End))";
static const char recursive_enum_match_two_source[] =
    "Tree = #{ End; Fork(left : Tree) (right : Tree); };"
    "pick = \\ (t : Tree) -> Tree = ^ t {"
    "End => Tree.End; Fork left right => left; }; pick";
static const char recursive_enum_match_mixed_source[] =
    "Nat=.nat;Tree = #{ End;"
    "Fork(left : Tree) (value : Nat) (right : Tree); };"
    "pick = \\ (t : Tree) -> Nat = ^ t {"
    "End => 0; Fork left value right => value; };"
    "pick (Tree.Fork Tree.End 7 Tree.End)";
static const char recursive_enum_fold_open[] =
    "Nat=.nat;Tree = #{ End; Node(child : Tree); };"
    "size = \\ (t : Tree) -> Nat = ^ t {"
    "End => 0; Node child => Nat.S (size child); }; size";
static const char recursive_enum_match_outer_type[] =
    "Tree = #{ End; Fork(left : Tree) (right : Tree); };"
    "choose = \\ (A : $ { 0 }) (x : A) (t : Tree) -> A = ^ t {"
    "End => x; Fork left right => x; }; choose";
static const char recursive_enum_fold_left[] =
    "Nat=.nat;Tree = #{ Tip(value : Nat);"
    "Fork(left : Tree) (value : Nat) (right : Tree); };"
    "f = \\ (t : Tree) -> Nat = ^ t {"
    "Tip v => v; Fork l v r => f l; };"
    "f (Tree.Fork (Tree.Tip 1) 7 (Tree.Tip 2))";
static const char recursive_enum_fold_right[] =
    "Nat=.nat;Tree = #{ Tip(value : Nat);"
    "Fork(left : Tree) (value : Nat) (right : Tree); };"
    "f = \\ (t : Tree) -> Nat = ^ t {"
    "Tip v => v; Fork l v r => f r; };"
    "f (Tree.Fork (Tree.Tip 1) 7 (Tree.Tip 2))";
static const char recursive_enum_fold_successor[] =
    "Nat = .nat; Tree = #{ Tip(value : Nat); Node(child : Tree); };"
    "f = \\ (t : Tree) -> Nat = ^ t {"
    "Tip n => n; Node child => Nat.S (f child); };"
    "f (Tree.Node (Tree.Tip 1))";
static const char recursive_enum_fold_parent[] =
    "Nat = .nat; Tree = #{ Tip(value : Nat); Node(child : Tree); };"
    "f = \\ (t : Tree) -> Nat = ^ t {"
    "Tip n => n; Node child => f t; }; f";
static const char recursive_enum_fold_capture[] =
    "Nat = .nat; Tree = #{ Tip(value : Nat); Node(child : Tree); };"
    "weight = \\ (x : Tree) -> Nat = 0;"
    "f = \\ (t : Tree) -> Nat = ^ t {"
    "Tip n => weight t; Node child => f child; }; f";
static const char recursive_enum_fold_first_self[] =
    "Nat = .nat; Tree = #{ Tip(value : Nat); Node(child : Tree); };"
    "f = \\ (t : Tree) -> Nat = ^ t {"
    "Node child => f child; Tip n => n; }; f";
static const char recursive_enum_fold_inner_child[] =
    "Nat = .nat; Tree = #{ End; Fork(left : Tree) (right : Tree); };"
    "f = \\ (t : Tree) -> Nat = ^ t { End => 0;"
    "Fork l r => ^ l { End => 1; Fork a b => f a; }; };"
    "f (Tree.Fork (Tree.Fork Tree.End Tree.End) Tree.End)";
static const char recursive_enum_fold_inner_outer[] =
    "Nat = .nat; Tree = #{ End; Fork(left : Tree) (right : Tree); };"
    "f = \\ (t : Tree) -> Nat = ^ t { End => 0;"
    "Fork l r => ^ l { End => f l; Fork a b => f l; }; };"
    "f (Tree.Fork (Tree.Fork Tree.End Tree.End) Tree.End)";
static const char recursive_enum_fold_accumulator[] =
    "Nat = .nat; Tree = #{ Tip(value : Nat); Node(child : Tree); };"
    "fold = \\ (t : Tree) -> Nat -> Nat = ^ t {"
    "Tip n => \\ (a : Nat) -> Nat = Nat.S a;"
    "Node child => \\ (a : Nat) -> Nat ="
    " (fold child) (Nat.S a); };"
    "(fold (Tree.Node (Tree.Tip 0))) 0";
static const char enum_fields_alias_source[] =
    "Nat=.nat;N=Nat;Row = #{ Name (value : N); }; Row.Name 3";
static const char enum_fields_match_source[] =
    "Nat=.nat;Row = #{ Apply; Name (first : Nat) (second : Nat); };"
    "pick = \\ (r : Row) -> Nat = ^ r { Apply => 0; Name a b => b; };"
    "pick (Row.Name 3 5)";
static const char enum_fields_match_swapped_source[] =
    "Nat=.nat;Row = #{ Apply; Name (first : Nat) (second : Nat); };"
    "pick = \\ (r : Row) -> Nat = ^ r { Name a b => a; Apply => 0; };"
    "pick (Row.Name 3 5)";
static const char enum_fields_match_single_source[] =
    "Nat=.nat;Row = #{ Name (first : Nat) (second : Nat); };"
    "pick = \\ (r : Row) -> Nat = ^ r { Name a b => a; };"
    "pick (Row.Name 3 5)";
static const char enum_fields_match_outer_source[] =
    "Nat=.nat;Row = #{ Apply; Name (a : Nat) (b : Nat); };"
    "\\ (A : $ { 0 }) (x : A) (r : Row) -> A = "
    "^ r { Name a b => x; Apply => x; }";
static const char enum_fields_match_recursive_source[] =
    "Nat=.nat;Row = #{ Apply; Name (a : Nat) (b : Nat); };"
    "f = \\ (r : Row) (n : Nat) -> Nat = ^ n { Zero => 1;"
    "S k => ^ r { Name a b => f r k; Apply => 0; }; };"
    "f (Row.Name 3 5) 2";
static const char enum_under_binder_source[] =
    "F = \\ (T : $ { 0 }) -> $ { 0 } = #{ A; }; "
    "\\ (P : $ { 0 }) (Q : $ { 0 }) (x : F P) -> F Q = x";
static const char poly_nat_source[] =
    "Nat = .nat; id = \\ (A : $ { 0 }) (x : A) -> A = x; id Nat";
static const char nat_match_source[] =
    "Nat = .nat; \\ (n : Nat) -> Nat = "
    "^ n { Zero => 0; S k => k; }";
static const char nat_match_application_source[] =
    "Nat = .nat; pred = \\ (n : Nat) -> Nat = "
    "^ n { Zero => 0; S k => k; }; pred 3";
static const char nat_match_nested_source[] =
    "Nat = .nat; \\ (n : Nat) -> Nat = "
    "^ n { Zero => ^ n { Zero => 0; S j => j; }; S k => k; }";
static const char nat_match_level_source[] =
    "Nat = .nat; \\ (n : Nat) -> $ { 0 } = "
    "^ n { Zero => Nat; S k => Nat -> Nat; }";
static const char nat_match_outer_source[] =
    "Nat = .nat; \\ (A : $ { 0 }) (a : A) (n : Nat) -> A = "
    "^ n { Zero => a; S k => a; }";
static const char nat_recursive_source[] =
    "Nat=.nat;down=\\ (n:Nat)->Nat= ^ n {Zero=>0;S k=>down k;};down 4";
static const char nat_trailing_source[] =
    "Nat=.nat;keep=\\ (n:Nat)(x:Nat)->Nat= "
    "^ n {Zero=>x;S k=>keep k x;};keep 3 7";
static const char nat_leading_trailing_source[] =
    "Nat=.nat;keep=\\ (a:Nat)(n:Nat)(x:Nat)->Nat= "
    "^ n {Zero=>a;S k=>keep a k x;};keep 5 3 7";
static const char nat_function_accumulator_source[] =
    "Nat=.nat;walk=\\ (n:Nat)->Nat->Nat= ^ n {"
    "Zero=>\\ (a:Nat)->Nat=a;"
    "S k=>\\ (a:Nat)->Nat=(walk k) (Nat.S a);};walk 3 4";
static const char list_function_accumulator_source[] =
    "Nat=.nat;List=.list;walk=\\ (xs:List Nat)->Nat->Nat= ^ xs {"
    "Nil=>\\ (a:Nat)->Nat=a;"
    "Cons h t=>\\ (a:Nat)->Nat=(walk t) (Nat.S a);};"
    "walk (List.Cons Nat 2 (List.Cons Nat 3 (List.Nil Nat))) 4";
static const char list_head_accumulator_source[] =
    "Nat=.nat;List=.list;walk=\\ (xs:List Nat)->Nat->Nat= ^ xs {"
    "Nil=>\\ (a:Nat)->Nat=a;"
    "Cons h t=>\\ (a:Nat)->Nat=(walk t) h;};"
    "walk";
static const char bad_function_accumulator_parent[] =
    "Nat=.nat;List=.list;walk=\\ (xs:List Nat)->Nat->Nat= "
    "^ xs {Nil=>\\ (a:Nat)->Nat=a;"
    "Cons h t=>\\ (a:Nat)->Nat=(walk xs) h;};walk";
static const char bad_function_accumulator_shadow[] =
    "Nat=.nat;List=.list;walk=\\ (xs:List Nat)->"
    "List Nat->Nat= ^ xs {Nil=>\\ (a:List Nat)->Nat=0;"
    "Cons h t=>\\ (t:List Nat)->Nat=(walk t) t;};walk";
static const char nat_recursive_subject_source[] =
    "Nat=.nat;down=\\ (n:Nat)->Nat= ^ n {"
    "Zero=>0;S k=> ^ down k {Zero=>0;S j=>j;};};down 2";
static const char nat_recursive_pi_source[] =
    "Nat=.nat; F = \\ (n : Nat) -> $ { 0 } = "
    "^ n { Zero => Nat; S k => F k -> F k; }; F 2";
#define CHOOSE_HEAD "Nat=.nat;choose=\\ (a:Nat)(b:Nat)(n:Nat)->Nat= " \
    "^ n {Zero=>a;S k=>"
#define CHOOSE_TAIL ";};choose 2 3 2"
static const char nat_two_fixed_source[] = CHOOSE_HEAD
    "choose a b k" CHOOSE_TAIL;
static const char nat_two_fixed_inner_source[] = CHOOSE_HEAD
    "(\\ (x:Nat)->Nat=choose a b k) 0" CHOOSE_TAIL;
static const char nat_two_fixed_inner_two_source[] = CHOOSE_HEAD
    "(\\ (x:Nat)(y:Nat)->Nat=choose a b k) 0 1" CHOOSE_TAIL;
static const char nat_two_fixed_generic_source[] =
    "Nat=.nat;keep=\\ (A:$ { 0 })(x:A)(n:Nat)->A= "
    "^ n {Zero=>x;S k=>keep A x k;};keep Nat 3 2";
static const char nat_generic_inner_source[] =
    "Nat=.nat;keep=\\ (A:$ { 0 })(x:A)(n:Nat)->A= "
    "^ n {Zero=>x;S k=>(\\ (y:A)->A=keep A x k) x;};keep Nat 3 2";
static const char list_generic_inner_source[] =
    "Nat=.nat;List=.list;last=\\ (A:$ { 0 })(d:A)(xs:List A)->A= "
    "^ xs {Nil=>d;Cons h t=>(\\ (y:A)->A=last A d t) h;};"
    "last Nat 9 (List.Cons Nat 1 (List.Nil Nat))";
static const char list_generic_inner_two_source[] =
    "Nat=.nat;List=.list;last=\\ (A:$ { 0 })(d:A)(xs:List A)->A= "
    "^ xs {Nil=>d;Cons h t=>(\\ (y:A)(z:A)->A=last A d t) h d;};"
    "last Nat 9 (List.Cons Nat 1 (List.Nil Nat))";
static const char nat_match_inner_lambda_source[] =
    "Nat=.nat;f=\\ (n:Nat)->Nat= ^ n {Zero=>0;"
    "S k=>(\\ (x:Nat)->Nat=x) k;};f 1";
static const char list_identity_source[] =
    "Nat = .nat; List = .list; "
    "\\ (xs : List Nat) -> List Nat = xs";
static const char list_match_source[] =
    "Nat = .nat; List = .list; "
    "\\ (A : $ { 0 }) (d : A) (xs : List A) -> A = "
    "^ xs { Nil => d; Cons h t => h; }";
static const char list_match_tail_source[] =
    "Nat = .nat; List = .list; "
    "\\ (A : $ { 0 }) (xs : List A) -> List A = "
    "^ xs { Nil => xs; Cons h t => t; }";
static const char list_constructor_source[] =
    "Nat = .nat; List = .list; L = List; "
    "\\ (A : $ { 0 }) (x : A) -> List A = "
    "L.Cons A x (L .Nil A)";
#define APPEND_HEAD "Nat=.nat;List=.list;append=\\ (ys:List Nat) " \
    "(xs:List Nat)->List Nat= ^ xs {Nil=>ys;Cons h t=>"
#define APPEND_TAIL ";};append (List.Cons Nat 3 (List.Nil Nat)) " \
    "(List.Cons Nat 1 (List.Cons Nat 2 (List.Nil Nat)))"
static const char list_append_source[] = APPEND_HEAD
    "List.Cons Nat h (append ys t)" APPEND_TAIL;
#define BYTE_APPEND_HEAD "U8=.b;List=.l;Bytes=List U8;" \
    "append=\\ (left:Bytes)(right:Bytes)->Bytes= ^ left {" \
    "Nil=>right;Cons head tail=>"
#define BYTE_APPEND_TAIL ";};append " \
    "(List.Cons U8 3 (List.Nil U8)) (List.Cons U8 4 (List.Nil U8))"
static const char byte_append_trailing_source[] = BYTE_APPEND_HEAD
    "List.Cons U8 head (append tail right)" BYTE_APPEND_TAIL;
static const char list_type_append_source[] =
    "Nat=.nat;List=.list;append=\\ (ys:List Nat) "
    "(xs:List Nat)-> $ { 0 }= ^ xs {"
    "Nil=>List Nat;Cons h t=>append ys t;};append";
static const char list_to_nat_source[] =
    "Nat=.nat;List=.list;zeroOnList=\\ (xs:List Nat)->Nat= "
    "^ xs {Nil=>0;Cons h t=>zeroOnList t;};"
    "zeroOnList (List.Cons Nat 1 (List.Nil Nat))";
static const char list_repeat_source[] =
    "Nat=.nat;List=.list;rep=\\ (n:Nat)->List Nat= "
    "^ n {Zero=>List.Nil Nat;S k=>"
    "List.Cons Nat 7 (rep k);};rep 2";
static const char list_two_fixed_source[] =
    "Nat=.nat;List=.list;grow=\\ (a:List Nat)(b:Nat)"
    "(xs:List Nat)->List Nat= ^ xs {"
    "Nil=>List.Cons Nat b a;"
    "Cons h t=>List.Cons Nat h (grow a b t);};"
    "grow (List.Nil Nat) 9 (List.Cons Nat 1 (List.Nil Nat))";
static const char nat_recursive_nested_match_source[] =
    "Nat=.nat;f=\\ (g:Nat)(n:Nat)->Nat= ^ n {"
    "Zero=>g;S k=> ^ g {Zero=>0;S j=>f g k;};};f 2 3";
static const char nat_recursive_inner_answer_source[] =
    "Nat=.nat;f=\\ (n:Nat)->Nat= ^ n {"
    "Zero=>1;S k=> ^ f k {Zero=>0;S j=>f k;};};f 2";
static const char nat_recursive_current_subject_source[] =
    "Nat=.nat;plus=\\ (a:Nat)(b:Nat)->Nat= ^ b {"
    "Zero=>a;S k=>Nat.S (plus a k);};"
    "f=\\ (n:Nat)->Nat= ^ n {"
    "Zero=>0;S k=>plus (f k) (Nat.S k);};f 2";
static const char list_recursive_nested_match_source[] =
    "Nat=.nat;List=.list;len=\\ (xs:List Nat)->Nat= ^ xs {"
    "Nil=>0;Cons h t=> ^ h {Zero=>Nat.S (len t);"
    "S j=>Nat.S (len t);};};"
    "len (List.Cons Nat 2 (List.Cons Nat 1 (List.Nil Nat)))";
static const char nested_arrow_source[] =
    "\\ (A : $ { 0 }) (f : A -> A -> A) (x : A) -> A = f x x";
static const char shifted_nested_arrow_source[] =
    "\\ (A : $ { 0 }) (B : $ { 0 }) -> $ { 0 } = A -> B -> A";
static const char good_three[] =
    "\\ (A : $ { 0 }) (B : $ { 0 }) (x : A) -> A = x";
static const char top_sort_source[] = "T = $ { 254 }; T";

static void fill_deep_arrow(char text[512]) {
    const char prefix[] = "Nat = .nat; F = ";
    size_t at = sizeof(prefix) - 1;
    memcpy(text, prefix, at);
    for (size_t i = 0; i < 62; ++i) {
        memcpy(text + at, "Nat -> ", 7);
        at += 7;
    }
    memcpy(text + at, "Nat; F", sizeof("Nat; F"));
}

static void fill_deep_lambda(char text[512]) {
    const char prefix[] = "Nat = .nat; \\ ";
    size_t at = sizeof(prefix) - 1;
    memcpy(text, prefix, at);
    for (size_t i = 0; i < 40; ++i) {
        char binder[] = "(a : Nat) ";
        binder[1] = i < 26 ? (char)('a' + i) : (char)('A' + i - 26);
        memcpy(text + at, binder, sizeof(binder) - 1);
        at += sizeof(binder) - 1;
    }
    memcpy(text + at, "-> Nat = a", sizeof("-> Nat = a"));
}

static int source_key_tag(uint8_t tag, const char *key, const char *text,
                          uint8_t *output, size_t capacity, size_t *length) {
    uint8_t input[512] = {0, 0};
    size_t key_size = strlen(key), size = strlen(text);
    if (key_size > 255 || size + key_size > sizeof(input) - 2)
        return -1;
    input[0] = tag;
    input[1] = (uint8_t)key_size;
    memcpy(input + 2, key, key_size);
    memcpy(input + 2 + key_size, text, size);
    source_scratch[SOURCE_SCRATCH_WORDS] = UINT64_C(0x1423b6e50ac9d778);
    int status = dependentSourceCheck(input, size + key_size + 2, 8192, output,
                                      capacity, length, source_scratch,
                                      SOURCE_SCRATCH_WORDS);
    return source_scratch[SOURCE_SCRATCH_WORDS] ==
                   UINT64_C(0x1423b6e50ac9d778)
               ? status
               : -1;
}

static int source_key(const char *key, const char *text, uint8_t *output,
                      size_t capacity, size_t *length) {
    return source_key_tag(0, key, text, output, capacity, length);
}

static int source(const char *text, uint8_t *output, size_t capacity,
                  size_t *length) {
    return source_key("", text, output, capacity, length);
}

static int source_two_tag(uint8_t tag, const char *first, const char *second,
                          const char *text, uint8_t *output, size_t capacity,
                          size_t *length) {
    uint8_t input[512];
    size_t a = strlen(first), b = strlen(second), size = strlen(text);
    if (a > 255 || b > 255 || a + b + size + 3 > sizeof(input))
        return -1;
    input[0] = tag;
    input[1] = (uint8_t)a;
    memcpy(input + 2, first, a);
    input[2 + a] = (uint8_t)b;
    memcpy(input + 3 + a, second, b);
    memcpy(input + 3 + a + b, text, size);
    source_scratch[SOURCE_SCRATCH_WORDS] = UINT64_C(0x1423b6e50ac9d778);
    int status = dependentSourceCheck(input, a + b + size + 3, 8192,
                                      output, capacity, length, source_scratch,
                                      SOURCE_SCRATCH_WORDS);
    return source_scratch[SOURCE_SCRATCH_WORDS] ==
                   UINT64_C(0x1423b6e50ac9d778)
               ? status
               : -1;
}

static int source_two(const char *first, const char *second,
                      const char *text, uint8_t *output, size_t capacity,
                      size_t *length) {
    return source_two_tag(1, first, second, text, output, capacity, length);
}

static int source_three(const char *first, const char *second,
                        const char *third, const char *text,
                        uint8_t *output, size_t capacity, size_t *length) {
    uint8_t input[512];
    size_t a = strlen(first), b = strlen(second), c = strlen(third);
    size_t size = strlen(text);
    if (a > 255 || b > 255 || c > 255 ||
        a + b + c + size + 4 > sizeof(input))
        return -1;
    input[0] = 5;
    input[1] = (uint8_t)a;
    memcpy(input + 2, first, a);
    input[2 + a] = (uint8_t)b;
    memcpy(input + 3 + a, second, b);
    input[3 + a + b] = (uint8_t)c;
    memcpy(input + 4 + a + b, third, c);
    memcpy(input + 4 + a + b + c, text, size);
    source_scratch[SOURCE_SCRATCH_WORDS] = UINT64_C(0x1423b6e50ac9d778);
    int status = dependentSourceCheck(input, a + b + c + size + 4, 8192,
                                      output, capacity, length, source_scratch,
                                      SOURCE_SCRATCH_WORDS);
    return source_scratch[SOURCE_SCRATCH_WORDS] ==
                   UINT64_C(0x1423b6e50ac9d778)
               ? status
               : -1;
}

static int replays(const uint8_t *package, size_t length) {
    uint8_t answer[8], packet[4097];
    size_t answer_length = 0;
    if (length > sizeof(packet) - 1)
        return 0;
    packet[0] = 17;
    memcpy(packet + 1, package, length);
    proof_scratch[1048576] = UINT64_C(0x1423b6e50ac9d778);
    return dependentProof(packet, length + 1, 8192, answer, sizeof(answer),
                          &answer_length, proof_scratch, 1048576) == 0 &&
           answer_length == 1 && answer[0] == 1 &&
           proof_scratch[1048576] == UINT64_C(0x1423b6e50ac9d778);
}

static int has_form12(const uint8_t *package, size_t length) {
    for (size_t i = 0; i + 1 < length; ++i)
        if (package[i] == 0x88 && package[i + 1] == 12)
            return 1;
    return 0;
}

static int has_form6(const uint8_t *package, size_t length) {
    for (size_t i = 0; i + 1 < length; ++i)
        if (package[i] == 0x84 && package[i + 1] == 6)
            return 1;
    return 0;
}

int check_dependent_source(void) {
    static const char bad[] =
        "\\ (A : $ { 0 }) (B : $ { 0 }) (x : A) -> B = x";
    static const char nested_bad[] =
        "\\ (A : $ { 0 }) (B : $ { 0 }) (a : A) -> A = "
        "(\\ (x : A) -> B = x) a";
    static const char bad_domain[] =
        "\\ (A : $ { 0 }) (x : A) -> $ { 0 } = x -> A";
    static const char bad_codomain[] =
        "\\ (A : $ { 0 }) (x : A) -> $ { 0 } = A -> x";
    static const char bad_argument[] =
        "\\ (A : $ { 0 }) (B : $ { 0 }) (f : A -> A) "
        "(b : B) -> A = f b";
    static const char bad_named_type[] =
        "T = $ { 0 }; U = $ { 1 }; \\ (A : T) -> U = A";
    static const char shadowed_wrong[] =
        "A = $ { 0 }; \\ (A : $ { 0 }) -> $ { 1 } = A";
    static const char bad_applied_argument[] =
        "Nat = .nat; id = \\ (A : $ { 0 }) (x : A) -> A = x; id Nat Nat";
    static const char bad_final_arrow[] = "Nat = .nat; 5 -> Nat";
    static const uint8_t prefix[] =
        "\x88\x6csigmal-proof\x02\x65" "first\x80\x82"
        "\x82\x67profile\x63Nat\x82\x67profile\x64Unit";
    static const uint8_t identity[] = {
        0x80,
        0x83, 3, 0x82, 2, 0, 0x83, 3, 0x82, 0, 0, 0x82, 0, 1,
        0x83, 4, 0x82, 2, 0, 0x83, 4, 0x82, 0, 0, 0x82, 0, 0,
    };
    static const uint8_t shifted[] = {
        0x80,
        0x83, 3, 0x82, 2, 0, 0x82, 2, 1,
        0x83, 4, 0x82, 2, 0, 0x83, 3, 0x82, 2, 0, 0x82, 0, 1,
    };
    static const uint8_t interior[] = {
        0x80,
        0x83, 3, 0x82, 2, 0,
        0x83, 3, 0x83, 3, 0x82, 0, 0, 0x82, 0, 1,
        0x83, 3, 0x82, 0, 1, 0x82, 0, 2,
        0x83, 4, 0x82, 2, 0,
        0x83, 4, 0x83, 3, 0x82, 0, 0, 0x82, 0, 1,
        0x83, 4, 0x82, 0, 1,
        0x83, 5, 0x82, 0, 1, 0x82, 0, 0,
    };
    static const uint8_t one_definition[] = {
        0x81, 0x82,
        0x83, 3, 0x82, 2, 0, 0x83, 3, 0x82, 0, 0, 0x82, 0, 1,
        0x83, 4, 0x82, 2, 0, 0x83, 4, 0x82, 0, 0, 0x82, 0, 0,
        0x83, 3, 0x82, 2, 0, 0x83, 3, 0x82, 0, 0, 0x82, 0, 1,
        0x82, 1, 0,
    };
    static const uint8_t nat_definition[] = {
        0x82,
        0x82, 0x82, 2, 0, 0x82, 10, 0,
        0x82, 0x82, 10, 0, 0x83, 19, 0x81, 0, 5,
        0x83, 3, 0x82, 1, 0, 0x82, 1, 0,
        0x83, 4, 0x82, 1, 0, 0x82, 1, 1,
    };
    static const uint8_t empty_definition[] = {
        0x81, 0x82, 0x82, 0x02, 0x01, 0x82, 0x02, 0x00,
        0x82, 0x0a, 0x01, 0x83, 0x0b, 0x01, 0x82, 0x00,
        0x64, 0x75, 0x6e, 0x69, 0x74,
    };
    static const uint8_t alias_chain[] = {
        0x83, 0x82, 0x83, 0x03, 0x82, 0x02, 0x00, 0x83, 0x03, 0x82, 0x00, 0x00,
        0x82, 0x00, 0x01, 0x83, 0x04, 0x82, 0x02, 0x00, 0x83, 0x04, 0x82, 0x00,
        0x00, 0x82, 0x00, 0x00, 0x82, 0x83, 0x03, 0x82, 0x02, 0x00, 0x83, 0x03,
        0x82, 0x00, 0x00, 0x82, 0x00, 0x01, 0x82, 0x01, 0x00, 0x82, 0x83, 0x03,
        0x82, 0x02, 0x00, 0x83, 0x03, 0x82, 0x00, 0x00, 0x82, 0x00, 0x01, 0x82,
        0x01, 0x01, 0x83, 0x03, 0x82, 0x02, 0x00, 0x83, 0x03, 0x82, 0x00, 0x00,
        0x82, 0x00, 0x01, 0x82, 0x01, 0x02,
    };
    static const uint8_t applied_definition[] = {
        0x81, 0x82, 0x83, 0x03, 0x82, 0x02, 0x00, 0x83, 0x03, 0x82, 0x00, 0x00,
        0x82, 0x00, 0x01, 0x83, 0x04, 0x82, 0x02, 0x00, 0x83, 0x04, 0x82, 0x00,
        0x00, 0x82, 0x00, 0x00, 0x83, 0x03, 0x82, 0x02, 0x00, 0x83, 0x03, 0x82,
        0x00, 0x00, 0x82, 0x00, 0x01, 0x83, 0x04, 0x82, 0x02, 0x00, 0x83, 0x04,
        0x82, 0x00, 0x00, 0x83, 0x05, 0x83, 0x05, 0x82, 0x01, 0x00, 0x82, 0x00,
        0x01, 0x82, 0x00, 0x00,
    };
    static const uint8_t shadowed_definition[] = {
        0x81, 0x82, 0x82, 0x02, 0x02, 0x82, 0x02, 0x01, 0x83, 0x03, 0x82, 0x02,
        0x00, 0x83, 0x03, 0x82, 0x00, 0x00, 0x82, 0x00, 0x01, 0x83, 0x04, 0x82,
        0x02, 0x00, 0x83, 0x04, 0x82, 0x00, 0x00, 0x82, 0x00, 0x00,
    };
    static const uint8_t final_application[] = {
        0x82, 0x82, 0x82, 0x02, 0x00, 0x82, 0x0a, 0x00, 0x82, 0x83, 0x03, 0x82,
        0x02, 0x00, 0x83, 0x03, 0x82, 0x00, 0x00, 0x82, 0x00, 0x01, 0x83, 0x04,
        0x82, 0x02, 0x00, 0x83, 0x04, 0x82, 0x00, 0x00, 0x82, 0x00, 0x00, 0x82,
        0x01, 0x00, 0x83, 0x05, 0x83, 0x05, 0x82, 0x01, 0x01, 0x82, 0x01, 0x00,
        0x83, 0x13, 0x81, 0x00, 0x05,
    };
    static const uint8_t applied_body[] = {
        0x83, 0x82, 0x82, 0x02, 0x00, 0x82, 0x0a, 0x00, 0x82, 0x83, 0x03, 0x82,
        0x02, 0x00, 0x83, 0x03, 0x82, 0x00, 0x00, 0x82, 0x00, 0x01, 0x83, 0x04,
        0x82, 0x02, 0x00, 0x83, 0x04, 0x82, 0x00, 0x00, 0x82, 0x00, 0x00, 0x82,
        0x82, 0x01, 0x00, 0x83, 0x05, 0x83, 0x05, 0x82, 0x01, 0x01, 0x82, 0x01,
        0x00, 0x83, 0x13, 0x81, 0x00, 0x05, 0x82, 0x01, 0x00, 0x82, 0x01, 0x02,
    };
    static const uint8_t shifted_nested_arrow[] = {
        0x80, 0x83, 0x03, 0x82, 0x02, 0x00, 0x83, 0x03, 0x82, 0x02, 0x00, 0x82,
        0x02, 0x00, 0x83, 0x04, 0x82, 0x02, 0x00, 0x83, 0x04, 0x82, 0x02, 0x00,
        0x83, 0x03, 0x82, 0x00, 0x01, 0x83, 0x03, 0x82, 0x00, 0x01, 0x82, 0x00,
        0x03,
    };
    uint8_t package[4096], answer[8];
    size_t length = 0;
    int status = source(identity_source, package, sizeof(package), &length);
    if (status != 0 ||
        length != sizeof(prefix) - 1 + sizeof(identity) ||
        memcmp(package, prefix, sizeof(prefix) - 1) != 0 ||
        memcmp(package + sizeof(prefix) - 1, identity,
               sizeof(identity)) != 0)
        return 1;
    if (!replays(package, length))
        return 2;
    if (source_key_tag(7, "bool", "Bool = .bool;", package,
                       sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 77;
    if (source_key_tag(7, "bool", "Bool = .bool; 3", package,
                       sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 78;
    if (source_key_tag(7, "bool", bool_match_source,
                       package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 72;
    if (source_key_tag(7, "bool", "Bool = .bool; \\ (b : Bool) -> Bool = "
                       "^ b { False => Bool.True; }",
                       answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 73;
    if (source_key_tag(7, "bool", "Bool = .bool; X = #{ False; True; }; "
                       "\\ (x : X) -> Bool = x",
                       answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 74;
    if (source_key_tag(7, "bool", bool_reduction_source,
                       package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 75;
    if (source_key_tag(7, "bool", "Bool = .bool; T = \\ (b : Bool) "
                       "-> $ { 0 } = ^ b { True => Bool -> Bool; "
                       "False => Bool; }; \\ (x : T Bool.True) -> Bool = x",
                       answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 76;
    status = source("R = &{A:$ {0};};R", package, sizeof(package), &length);
    if (status != 0)
        return 108;
    if (!replays(package, length))
        return 109;
    if (source("R = (&{ A : $ { 0 }; }); R", package,
               sizeof(package), &length) != 0 || !replays(package, length))
        return 110;
    if (source_key("nat", "Nat = .nat; F = \\ (n : Nat) -> $ { 0 } = "
                   "^ n { Zero => Nat; S k => &{ a : F k; }; }; F 2",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 111;
    if (source_key("nat", "Nat = .nat; F = \\ (n : Nat) -> $ { 0 } = "
                   "&{ a : F; }; F", answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 119;
    if (source_key("nat", "Nat = .nat; T = \\ (m : Nat) -> $ { 0 } = Nat; "
                   "F = \\ (n : Nat) -> $ { 0 } = "
                   "^ n { Zero => Nat; S k => &{ a : T k; b : T k; }; }; F 2",
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 120;
    if (source("R = &{ inner : &{ x : $ { 0 }; }; }; R",
               package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 112;
    status = source(record_projection_source,
                    package, sizeof(package), &length);
    if (status != 0)
        return 113;
    if (!replays(package, length))
        return 114;
    if (source(record_shadow_source,
               package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 115;
    if (source_key("nat", record_value_source, package,
                   sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 121;
    if (source_key("nat", record_value_lambda_source, package,
                   sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 122;
    if (source(record_value_open_source, package,
               sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 125;
    if (source_two_tag(3, "b", "l", record_call_goal_source,
                       package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 255;
    if (source_two_tag(3, "b", "l",
                       "U8 = .b; List = .l; R = &{ x : U8; }; "
                       "g = \\ (r : R) -> R = r; "
                       "f = \\ (r : R) -> U8 = r.x; "
                       "f (g (&{ x = 7; }))",
                       package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 255;
    if (source_two_tag(3, "b", "l",
                       "U8 = .b; List = .l; R = &{ x : U8; }; "
                       "id = \\ (A : $ { 0 }) (x : A) -> A = x; "
                       "id R (&{ x = 7; })",
                       package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 255;
    if (source_two_tag(3, "b", "l",
                       "U8 = .b; List = .l; R = &{ x : U8; }; "
                       "Outer = &{ p : U8; }; "
                       "g = \\ (r : R) -> U8 = r.x; "
                       "h = \\ (r : Outer) -> U8 = r.p; "
                       "h (&{ p = g (&{ x = 7; }); })",
                       package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 255;
    if (source_two_tag(3, "b", "l",
                       "U8 = .b; List = .l; R = &{ x : U8; }; "
                       "f = \\ (r : R) -> U8 = r.x; "
                       "f (&{ x = 256; })",
                       answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 255;
    if (source_two_tag(3, "b", "l", record_local_goal_source,
                       package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 255;
    if (source_two_tag(3, "b", "l",
                       "U8 = .b; List = .l; R = &{ x : U8; }; "
                       "f = \\ (r : R) -> U8 = r.x; "
                       "{ a = { y = f (&{ x = 7; }); y }; a }",
                       package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 255;
    if (source_two_tag(3, "b", "l",
                       "U8 = .b; List = .l; R = &{ x : U8; }; "
                       "f = \\ (r : R) -> U8 = r.x; E = #{ A; B; }; "
                       "{ g = \\ (e : E) -> R = ^ e { A => &{ x = 7; }; "
                       "B => &{ x = 8; }; }; f (g E.A) }",
                       package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 255;
    if (source_two_tag(3, "b", "l",
                       "U8 = .b; List = .l; R = &{ x : U8; }; "
                       "f = \\ (r : R) -> U8 = r.x; "
                       "{ g = \\ (n : U8) -> R = { k = n; "
                       "&{ x = 7; } }; f (g 1) }",
                       package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 255;
    if (source_two_tag(3, "b", "l",
                       "U8 = .b; List = .l; R = &{ x : U8; }; "
                       "Outer = &{ p : R; }; "
                       "f = \\ (r : Outer) -> U8 = r.p.x; "
                       "{ y = f (&{ p = &{ x = 7; }; }); y }",
                       package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 255;
    if (source_two_tag(3, "b", "l",
                       "U8 = .b; List = .l; R = &{ x : U8; }; "
                       "f = \\ (r : R) -> U8 = r.x; "
                       "f { a = &{ x = 7; }; a }",
                       answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 255;
    if (source_two_tag(3, "b", "l",
                       "U8 = .b; List = .l; R = &{ x : U8; }; "
                       "Outer = &{ p : R; }; "
                       "f = \\ (r : Outer) -> U8 = r.p.x; "
                       "f (&{ p = { a = &{ x = 7; }; a }; })",
                       answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 255;
    if (source_two_tag(3, "b", "l",
                       "U8 = .b; List = .l; R = &{ x : U8; }; "
                       "\\ (n : U8) -> R = { k = n; "
                       "a = &{ x = 7; }; a }",
                       answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 255;
    if (source_two_tag(3, "b", "l",
                       "U8 = .b; List = .l; R = &{ x : U8; }; "
                       "E = #{ A; B; }; "
                       "\\ (e : E) -> R = { a = ^ e { "
                       "A => &{ x = 7; }; B => &{ x = 8; }; }; a }",
                       answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 255;
    if (source_two_tag(3, "b", "l",
                       "U8 = .b; List = .l; "
                       "{ h = \\ (A : $ { 0 }) (a : A) -> "
                       "&{ x : A; n : U8; } = { k = a; "
                       "&{ x = k; n = 7; } }; h }",
                       package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 255;
    if (source_key("nat", "Nat = .nat; p = &{ x = 1; x = 2; }; p",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 6)
        return 123;
    if (source_key("nat", "Nat = .nat; p = &{ x = y; y = 2; }; p",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 5)
        return 124;
    if (source("\\ (T : $ { 0 }) (a : T) -> "
               "&{ x : T; y : T; z : T; } = "
               "&{ x = a; y = x; z = T; }",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 126;
    if (source("R = &{item:A;A:$ {0};};R", answer, sizeof(answer),
               &length) != 4 || length != 1 || answer[0] != 5)
        return 116;
    if (source("R = &{A:$ {0};A:$ {0};};R", answer, sizeof(answer),
               &length) != 4 || length != 1 || answer[0] != 6)
        return 117;
    if (source("R = &{A:$ {0};};\\ (p:R)->p.A=p.missing", answer,
               sizeof(answer), &length) != 4 || length != 1 ||
        answer[0] != 7)
        return 118;
    if (source_key("nat", "&{ Zero; S; } = .nat; S Zero",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 128;
    if (source_key("nat", local_block_source, package,
                   sizeof(package), &length) != 0 ||
        !has_form6(package, length) || !replays(package, length))
        return 100;
    if (source("{x=1;{x=2;x}}", package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 101;
    if (source_key("nat", "Nat=.nat;f=\\ (n:Nat)->Nat=n;f {x=1;x}",
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 106;
    if (source("{x=1;x=2;x}", answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 6)
        return 102;
    if (source("{x=x;x}", answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 5)
        return 103;
    if (source_key("nat", "Nat=.nat;{Nat -> x=1;x}",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 1)
        return 107;
    if (source_key("nat", "Nat=.nat;g=\\ (h:Nat->Nat)->Nat=h 1;"
                   "^ g \\ (x:Nat)->Nat={x} {Zero=>0;S k=>k;}",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 1)
        return 104;
    // DECISION(2027-01-01): An extra argument on this self-call reports unsupported. Why: the restricted recursive-call checker rejects its shape before ordinary application typing. Rejected: expecting code 7 (the baseline checker returns 2).
    if (source_key("nat", "Nat=.nat;f=\\ (n:Nat)->Nat="
                   "{a=1;^ n {Zero=>0;S k=>f k a;}};f 1",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 105;
    if (source(good_three, package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 4;
    if (source(bad, answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 3;
    if (source(nested_bad, answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 5;
    if (source(shifted_source, package, sizeof(package), &length) != 0 ||
        length != sizeof(prefix) - 1 + sizeof(shifted) ||
        memcmp(package, prefix, sizeof(prefix) - 1) != 0 ||
        memcmp(package + sizeof(prefix) - 1, shifted,
               sizeof(shifted)) != 0 || !replays(package, length))
        return 6;
    if (source(interior_source, package, sizeof(package), &length) != 0 ||
        length != sizeof(prefix) - 1 + sizeof(interior) ||
        memcmp(package, prefix, sizeof(prefix) - 1) != 0 ||
        memcmp(package + sizeof(prefix) - 1, interior,
               sizeof(interior)) != 0 || !replays(package, length))
        return 7;
    if (source(result_arrow_source, package, sizeof(package), &length) != 0 ||
        length != sizeof(prefix) - 1 + sizeof(identity) ||
        memcmp(package, prefix, sizeof(prefix) - 1) != 0 ||
        memcmp(package + sizeof(prefix) - 1, identity,
               sizeof(identity)) != 0 || !replays(package, length))
        return 8;
    if (source(bad_domain, answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 9;
    if (source(bad_codomain, answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 10;
    if (source(bad_argument, answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 11;
    if (source(definition_source, package, sizeof(package), &length) != 0 ||
        length != sizeof(prefix) - 1 + sizeof(one_definition) ||
        memcmp(package, prefix, sizeof(prefix) - 1) != 0 ||
        memcmp(package + sizeof(prefix) - 1, one_definition,
               sizeof(one_definition)) != 0 || !replays(package, length))
        return 12;
    if (source(applied_definition_source, package, sizeof(package),
               &length) != 0 ||
        length != sizeof(prefix) - 1 + sizeof(applied_definition) ||
        memcmp(package, prefix, sizeof(prefix) - 1) != 0 ||
        memcmp(package + sizeof(prefix) - 1, applied_definition,
               sizeof(applied_definition)) != 0 || !replays(package, length))
        return 21;
    if (source(aliases_source, package, sizeof(package), &length) != 0 ||
        length != sizeof(prefix) - 1 + sizeof(alias_chain) ||
        memcmp(package, prefix, sizeof(prefix) - 1) != 0 ||
        memcmp(package + sizeof(prefix) - 1, alias_chain,
               sizeof(alias_chain)) != 0 || !replays(package, length))
        return 13;
    if (source(levels_source, package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 14;
    if (source(empty_definition_source, package, sizeof(package),
               &length) != 0 ||
        length != sizeof(prefix) - 1 + sizeof(empty_definition) ||
        memcmp(package, prefix, sizeof(prefix) - 1) != 0 ||
        memcmp(package + sizeof(prefix) - 1, empty_definition,
               sizeof(empty_definition)) != 0 || !replays(package, length))
        return 15;
    if (source(shadowed_name, package, sizeof(package), &length) != 0 ||
        length != sizeof(prefix) - 1 + sizeof(shadowed_definition) ||
        memcmp(package, prefix, sizeof(prefix) - 1) != 0 ||
        memcmp(package + sizeof(prefix) - 1, shadowed_definition,
               sizeof(shadowed_definition)) != 0 || !replays(package, length))
        return 16;
    if (source(bad_named_type, answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 17;
    if (source(named_codomain_source, package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 18;
    if (source(shadowed_wrong, answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 19;
    if (source_key("nat", nat_definition_source, package,
                   sizeof(package), &length) != 0 ||
        length != sizeof(prefix) - 1 + sizeof(nat_definition) ||
        memcmp(package, prefix, sizeof(prefix) - 1) != 0 ||
        memcmp(package + sizeof(prefix) - 1, nat_definition,
               sizeof(nat_definition)) != 0 || !replays(package, length))
        return 20;
    if (source_key("nat", final_application_source, package,
                   sizeof(package), &length) != 0 ||
        length != sizeof(prefix) - 1 + sizeof(final_application) ||
        memcmp(package, prefix, sizeof(prefix) - 1) != 0 ||
        memcmp(package + sizeof(prefix) - 1, final_application,
               sizeof(final_application)) != 0 || !replays(package, length))
        return 22;
    if (source_key("nat", applied_body_source, package,
                   sizeof(package), &length) != 0 ||
        length != sizeof(prefix) - 1 + sizeof(applied_body) ||
        memcmp(package, prefix, sizeof(prefix) - 1) != 0 ||
        memcmp(package + sizeof(prefix) - 1, applied_body,
               sizeof(applied_body)) != 0 || !replays(package, length))
        return 23;
    if (source(nested_arrow_source, package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 24;
    if (source(shifted_nested_arrow_source, package, sizeof(package),
               &length) != 0 ||
        length != sizeof(prefix) - 1 + sizeof(shifted_nested_arrow) ||
        memcmp(package, prefix, sizeof(prefix) - 1) != 0 ||
        memcmp(package + sizeof(prefix) - 1, shifted_nested_arrow,
               sizeof(shifted_nested_arrow)) != 0 || !replays(package, length))
        return 25;
    if (source_key("nat", bad_applied_argument, answer,
                   sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 26;
    if (source_key("nat", bad_final_arrow, answer,
                   sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 27;
    char deep_arrow[512];
    fill_deep_arrow(deep_arrow);
    if (source_key("nat", deep_arrow, package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 28;
    if (source(top_sort_source, package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 29;
    if (source("T = $ { 255 };", answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 30;
    char deep_lambda[512];
    fill_deep_lambda(deep_lambda);
    if (source_key("nat", deep_lambda, package, sizeof(package),
                   &length) != 0 || !replays(package, length))
        return 31;
    if (source_key("nat", poly_nat_source, package,
                   sizeof(package), &length) != 0 || !replays(package, length))
        return 32;
    if (source_two("nat", "list", list_identity_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 43;
    if (source_two_tag(3, "b", "l", byte_source, package,
                       sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 94;
    if (source_three("b", "l", "n", three_key_source,
                     package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 97;
    if (source_three("b", "l", "n", enum_fields_exe_source,
                     package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 223;
    if (source_three("b", "l", "n", enum_byte_field_source,
                     package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 228;
    if (source_three("b", "l", "n", enum_mixed_fields_source,
                     package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 230;
    if (source_three("b", "l", "n",
                     "U8=.b;List=.l;Nat=.n;"
                     "Row = #{ Byte (value : U8); }; Row.Byte 256",
                     answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 229;
    if (source_three("b", "l", "n",
                     "U8=.b;List=.l;Nat=.n;"
                     "Row = #{ Byte (value : U8); };"
                     "pick = \\ (r : Row) -> Nat = ^ r { Byte v => v; };"
                     "pick (Row.Byte 7)",
                     answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 231;
    if (source_three("b", "l", "b", three_key_source,
                     answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 6 ||
        source_three("b", "l", "", three_key_source,
                     answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 253 ||
        source_three("b", "l", "n", "U8=.b;List=.l;Nat=.other;",
                     answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 5 ||
        source_three("b", "l", "n", "Nat=.n;Nat.Bad",
                     answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7 ||
        source_three("b", "l", "n",
                     "U8=.b;Nat=.n;one=\\ (c:U8)->U8=c;one Nat.Zero",
                     answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 98;
    if (source_two_tag(3, "b", "l",
                       "U8=.b;one=\\ (code:U8)->U8=7;one 8",
                       package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 95;
    if (source_two_tag(3, "b", "l",
                       "U8=.b;one=\\ (code:U8)->U8=code;one 256",
                       answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7 ||
        source_two_tag(3, "b", "l",
                       "U8=.b;n=7;one=\\ (code:U8)->U8=code;one n",
                       answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 96;
    if (source_two("same", "same", list_identity_source,
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 6 ||
        source_two("nat", "list", "Nat = .other;",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 5)
        return 44;
    if (source_two("nat", "list", "Nat=.nat;List=.list;"
                   "\\ (xs : List Nat) -> Nat = xs",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 45;
    if (source_two("nat", "list", nat_match_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 46;
    if (source_two("nat", "list", list_match_source,
                   package, sizeof(package), &length) != 0 ||
        !has_form12(package, length) || !replays(package, length))
        return 47;
    if (source_two("nat", "list", list_match_tail_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 48;
    if (source_two("nat", "list", "Nat=.nat;List=.list;"
                   "\\ (A : $ { 0 }) (d : A) (xs : List A) -> A = "
                   "^ xs { Nil => d; Cons h t => t; }",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 49;
    if (source_two("nat", "list", "Nat=.nat;List=.list;"
                   "\\ (xs : List Nat) -> Nat = "
                   "^ xs { Nil => 0; Cons h => "
                   "\\ (x : Nat) -> Nat = h; }",
                   answer, sizeof(answer), &length) == 0)
        return 50;
    if (source_two("nat", "list", "Nat=.nat;List=.list;"
                   "\\ (A : $ { 0 }) (xs : List A) -> List A = "
                   "^ xs { Nil => xs; Cons h h => h; }",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 6)
        return 51;
    if (source_two("nat", "list", list_constructor_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 52;
    if (source_two("nat", "list", list_append_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 54;
    if (source_two_tag(3, "b", "l", byte_append_trailing_source,
                       package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 249;
    if (source_key("nat", nat_trailing_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 251;
    if (source_key("nat", nat_leading_trailing_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 253;
    if (source_key("nat", nat_function_accumulator_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 232;
    if (source_two("nat", "list", list_function_accumulator_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 233;
    if (source_two("nat", "list", list_head_accumulator_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 234;
    if (source_two("nat", "list", bad_function_accumulator_parent,
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 8)
        return 235;
    if (source_two("nat", "list", bad_function_accumulator_shadow,
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 8)
        return 236;
    if (source_key("nat", "Nat=.nat;keep=\\ (n:Nat)(x:Nat)->Nat= "
                   "^ n {Zero=>x;S k=>keep k (Nat.S x);};keep 3 7",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 8)
        return 252;
    if (source_key("nat",
                   "Nat=.nat;keep=\\ (a:Nat)(n:Nat)(x:Nat)->Nat= "
                   "^ n {Zero=>a;S k=>keep x k x;};keep 5 3 7",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 8)
        return 254;
    static const char *const bad_trailing_append[] = {
        BYTE_APPEND_HEAD "List.Cons U8 head (append left right)"
            BYTE_APPEND_TAIL,
        BYTE_APPEND_HEAD "List.Cons U8 head "
            "(append tail (List.Cons U8 head right))" BYTE_APPEND_TAIL,
        BYTE_APPEND_HEAD "List.Cons U8 head (append tail)"
            BYTE_APPEND_TAIL,
        BYTE_APPEND_HEAD "List.Cons U8 head "
            "(^ right { Nil=>append tail right;"
            " Cons x xs=>append tail xs; })" BYTE_APPEND_TAIL,
        "U8=.b;List=.l;Bytes=List U8;"
            "append=\\ (left:Bytes)(right:Bytes)->Bytes= ^ left {"
            "Nil=>left;Cons head tail=>List.Cons U8 head "
            "(append tail right);};append",
        "U8=.b;List=.l;Bytes=List U8;"
            "append=\\ (left:Bytes)(right:Bytes)->Bytes= ^ left {"
            "Nil=>right;Cons head right=>List.Cons U8 head "
            "(append right right);};append",
    };
    for (size_t i = 0;
         i < sizeof(bad_trailing_append) / sizeof(bad_trailing_append[0]);
         ++i) {
        if (source_two_tag(3, "b", "l", bad_trailing_append[i],
                           answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != (i == 4 ? 2 : 8))
            return 250;
    }
    if (source_key("nat", nat_recursive_pi_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 62;
    if (source_two("nat", "list", list_type_append_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 63;
    static const char *const bad_append[] = {
        APPEND_HEAD "List.Cons Nat h (append ys xs)" APPEND_TAIL,
        APPEND_HEAD "List.Cons Nat h (append xs t)" APPEND_TAIL,
        APPEND_HEAD "List.Cons Nat h (append ys)" APPEND_TAIL,
        APPEND_HEAD "List.Cons Nat h append" APPEND_TAIL,
        "Nat=.nat;List=.list;append=\\ (ys:List Nat) "
            "(xs:List Nat)->List Nat= ^ xs {"
            "Nil=>append ys xs;Cons h t=>t;};append",
        "Nat=.nat;List=.list;id=\\ (x:List Nat)->List Nat=x;"
            "append=\\ (ys:List Nat)(xs:List Nat)->List Nat="
            "id (^ xs {Nil=>ys;Cons h t=>"
            "List.Cons Nat h (append ys t);});append",
    };
    // DECISION(2027-01-01): The nested argument match reports unsupported. Why: both baseline and current checkers reject its shape before type checking. Rejected: expecting code 7 (neither checker reports it).
    for (size_t i = 0; i < sizeof(bad_append) / sizeof(bad_append[0]); ++i) {
        if (source_two("nat", "list", bad_append[i], answer,
                       sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != (i == 5 ? 2 : 8))
            return 55;
    }
    if (source_key("nat", nat_recursive_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length) ||
        source_key("nat", nat_two_fixed_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length) ||
        source_key("nat", nat_two_fixed_inner_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length) ||
        source_key("nat", nat_two_fixed_inner_two_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length) ||
        source_key("nat", nat_recursive_subject_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length) ||
        source_key("nat", nat_two_fixed_generic_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length) ||
        source_key("nat", nat_generic_inner_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length) ||
        source_two("nat", "list", list_generic_inner_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length) ||
        source_two("nat", "list", list_generic_inner_two_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length) ||
        source_key("nat", "Nat=.nat;down=\\ (n:Nat)->Nat= "
                   "^ n {Zero=>0;S k=>down n;};down 4",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 8)
        return 56;
    if (source_key("nat", CHOOSE_HEAD
                   "(\\ (x:Nat)-> $ { 0 }=choose a b k) 0"
                   CHOOSE_TAIL, answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 64;
    static const char *const bad_choose[] = {
        CHOOSE_HEAD "choose b a k" CHOOSE_TAIL,
        CHOOSE_HEAD "choose a a k" CHOOSE_TAIL,
        CHOOSE_HEAD "choose a b n" CHOOSE_TAIL,
        CHOOSE_HEAD "choose a b" CHOOSE_TAIL,
        CHOOSE_HEAD "(\\ (a:Nat)->Nat=choose a b k) 0" CHOOSE_TAIL,
    };
    for (size_t i = 0; i < sizeof(bad_choose) / sizeof(bad_choose[0]); ++i) {
        if (source_key("nat", bad_choose[i], answer,
                       sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 8)
            return 59;
    }
    if (source_key("nat", "Nat=.nat;f=\\ (a:Nat)->Nat="
                   "(\\ (n:Nat)->Nat= ^ n {Zero=>0;S k=>f a k;}) a;f 3",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 60;
    if (source_key("nat", nat_match_inner_lambda_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length) ||
        source_two("nat", "list", list_to_nat_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length) ||
        source_two("nat", "list", list_repeat_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length) ||
        source_two("nat", "list", list_two_fixed_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 57;
    if (source_key("nat", nat_recursive_nested_match_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length) ||
        source_key("nat", nat_recursive_inner_answer_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length) ||
        source_two("nat", "list", list_recursive_nested_match_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 224;
    if (source_key("nat", "Nat=.nat;f=\\ (n:Nat)->Nat= ^ n {"
                   "Zero=>0;S k=> ^ k {Zero=>0;S j=>f j;};};f 2",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 8 ||
        source_key("nat", "Nat=.nat;f=\\ (n:Nat)->Nat= ^ n {"
                   "Zero=> ^ n {Zero=>0;S j=>f j;};S k=>0;};f 1",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 8)
        return 225;
    if (source_key("nat", "Nat=.nat;"
                   "plus=\\ (a:Nat)(b:Nat)->Nat= ^ b {"
                   "Zero=>a;S k=>Nat.S (plus a k);};"
                   "f=\\ (n:Nat)->Nat= ^ n {"
                   "Zero=>0;S k=>plus (f k) n;};f 2",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2 ||
        source_key("nat", "Nat=.nat;f=\\ (n:Nat)->Nat= ^ n {"
                   "Zero=>n;S k=>f k;};f 2",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2 ||
        source_key("nat", "Nat=.nat;\\ (n:Nat)->Nat= ^ n {"
                   "Zero=>n;S k=>n;}",
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length) ||
        source_key("nat", nat_recursive_current_subject_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 226;
    if (source_key("nat", "Nat=.nat;plus=\\ (a:Nat)(b:Nat)->Nat= ^ b {"
                   "Zero=>a;S k=>Nat.S (plus a k);};"
                   "f=\\ (n:Nat)->Nat= ^ n {Zero=>0;"
                   "S k=> ^ k {Zero=>0;S j=>plus (f k) n;};};f 3",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2 ||
        source_key("nat", "Nat=.nat;plus=\\ (a:Nat)(b:Nat)->Nat= ^ b {"
                   "Zero=>a;S k=>Nat.S (plus a k);};"
                   "f=\\ (n:Nat)->Nat= ^ n {Zero=>0;"
                   "S k=>(\\ (x:Nat)->Nat=plus x n) (f k);};f 2",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2 ||
        source_two("nat", "list", "Nat=.nat;List=.list;"
                   "f=\\ (xs:List Nat)->List Nat= ^ xs {"
                   "Nil=>List.Nil Nat;Cons h t=> ^ xs {"
                   "Nil=>List.Nil Nat;Cons a r=>f t;};};"
                   "f (List.Nil Nat)",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 227;
    if (source_key("nat", "Nat=.nat;f=\\ (n:Nat)->Nat= ^ n {"
                   "Zero=>0;S k=> ^ k {Zero=>0;S j=>f n j;};};f 1",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 8)
        return 58;
    if (source_two("nat", "list", "Nat=.nat;List=.list;"
                   "\\ (List : $ { 0 }) -> $ { 0 } = List.Nil",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7 ||
        source_two("nat", "list", "Nat=.nat;List=.list;List.Bogus",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 53;
    if (source_key("nat", nat_match_source,
                   package, sizeof(package), &length) != 0 ||
        !has_form12(package, length) || !replays(package, length))
        return 33;
    if (source_key("nat", nat_match_application_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 34;
    if (source_key("nat", nat_match_nested_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 36;
    if (source_key("nat", nat_match_level_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 37;
    if (source_key("nat", nat_match_outer_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 38;
    if (source_key("nat", "Nat = .nat; \\ (n : Nat) -> Nat = "
                   "^ n { S => 0; Zero k => k; }",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 35;
    if (source_key("nat", "Nat = .nat; \\ (n : Nat) -> Nat = "
                   "^ n { Zero => 0; S k => Nat; }",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 39;
    if (source_key("nat", "Nat = .nat; ^ Nat { Zero => 0; S k => k; }",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 40;
    if (source_key("nat", "Nat = .nat; \\ (n : Nat) -> Nat = "
                   "^ n { Zero => 0; S a b => a; }",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 41;
    if (source_key("nat", "Nat = .nat; \\ (n : Nat) -> Nat = "
                   "^ n { Zero => 0; S a b => b; }",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 42;
    if (source_key("nat", "Nat=.nat;\\ (n:Nat)->Nat= "
                   "^ n {Zero x=>x;S k=>k;}",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 65;
    if (source_key("nat", "Nat=.nat;\\ (n:Nat)->Nat= "
                   "^ n {Zero=>0;S k=>k;Zero=>0;}",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 66;
    if (source_two("nat", "list", "Nat=.nat;List=.list;"
                   "\\ (xs:List Nat)->Nat= "
                   "^ xs {Nil=>0;Cons h t u=>h;}",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 67;
    if (source_key("nat", enum_match_zero_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 68;
    if (source_key("nat", "Nat=.nat;E = #{Zero;S;};"
                   "\\ (e:E)->Nat= ^ e {Zero=>0;S=>1;}",
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 69;
    if (source_two("nat", "list", "Nat=.nat;List=.list;"
                   "E = #{Nil;Cons;};\\ (e:E)->Nat= "
                   "^ e {Nil=>0;Cons=>1;}",
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 70;
    if (source_key("nat", enum_match_swapped_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 192;
    if (source_key("nat", enum_match_lambda_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 193;
    if (source_key("nat", enum_match_open_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 197;
    if (source_key("nat", enum_match_recursive_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 198;
    if (source_key("nat", enum_match_one_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 200;
    if (source_key("nat", enum_match_three_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 201;
    if (source_key("nat", enum_match_three_type_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 202;
    if (source_key("nat", enum_match_three_recursive_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 203;
    if (source_key("nat", enum_match_four_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 209;
    if (source_key("nat", nat_match_base_lambda_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 199;
    if (source_key("nat", "Nat=.nat;E = #{Left;Right;};"
                   "\\ (e:E)->Nat= ^ e {Left=>0;Left=>1;}",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 194;
    if (source_key("nat", "Nat=.nat;E = #{Left;Right;};"
                   "\\ (e:E)->Nat= ^ e {Left=>0;Other=>1;}",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 195;
    if (source_key("nat", "Nat=.nat;E = #{Left;Right;};"
                   "\\ (e:E)->Nat= ^ e {Left=>0;Right=>Nat;}",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 196;
    if (source_key("nat", "Nat=.nat;E = #{A;B;C;};"
                   "\\ (e:E)->Nat= ^ e {A=>0;B=>1;}",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 204;
    if (source_key("nat", "Nat=.nat;E = #{A;B;};"
                   "\\ (e:E)->Nat= ^ e {A=>0;}",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 210;
    if (source_key("nat", "Nat=.nat;E = #{A;B;C;};"
                   "\\ (e:E)->Nat= ^ e {A=>0;B=>1;A=>2;}",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 205;
    if (source_key("nat", "Nat=.nat;E = #{A;B;C;};"
                   "\\ (e:E)->Nat= ^ e {A=>0;B=>1;Other=>2;}",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 206;
    if (source_key("nat", "Nat=.nat;E = #{A;B;C;};"
                   "\\ (e:E)->Nat= ^ e {A=>0;B=>1;C=>Nat;}",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 207;
    if (source_key("nat", "Nat=.nat;E = #{A;B;C;};"
                   "\\ (e:E)->Nat= ^ e {A=>0;B=>1;C x=>2;}",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 208;
    if (source_key("nat", "Nat=.nat;E = #{Zero;};"
                   "\\ (e:E)->Nat= ^ e {Zero=>0;}",
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 71;
    if (source_key("nat", "Nat = .nat; \\ (n : Nat) -> Nat = "
                   "^ n { Zero => 0; S => 1; }",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 190;
    if (source(enum_left_source, package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 180;
    if (source(enum_right_source, package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 181;
    if (source(enum_three_source, package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 182;
    if (source(enum_alias_source, package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 183;
    if (source("Choice = #{ Left; Left; }; Choice.Left",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 184;
    if (source("Choice = #{ Left; Right; }; Choice.Middle",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 185;
    if (source("Empty = #{}; Empty", package,
               sizeof(package), &length) != 0 || !replays(package, length))
        return 186;
    if (source_two("nat", "list", enum_list_source, package,
                   sizeof(package), &length) != 0 || !replays(package, length))
        return 187;
    if (source_key("nat", enum_fields_source, package,
                   sizeof(package), &length) != 0 || !replays(package, length))
        return 214;
    if (source(recursive_enum_source, package,
               sizeof(package), &length) != 0 || !replays(package, length))
        return 240;
    if (source_key("nat", recursive_enum_asymmetric_source, package,
                   sizeof(package), &length) != 0 || !replays(package, length))
        return 248;
    if (source(recursive_enum_match_source, package,
               sizeof(package), &length) != 0 || !replays(package, length))
        return 237;
    if (source(recursive_enum_match_two_source, package,
               sizeof(package), &length) != 0 || !replays(package, length))
        return 238;
    if (source_key("nat", recursive_enum_match_mixed_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 239;
    if (source_key("nat", recursive_enum_fold_open,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 179;
    if (source(recursive_enum_match_outer_type, package,
               sizeof(package), &length) != 0 || !replays(package, length))
        return 178;
    if (source_key("nat", recursive_enum_fold_left, package,
                   sizeof(package), &length) != 0 || !replays(package, length))
        return 177;
    if (source_key("nat", recursive_enum_fold_right, package,
                   sizeof(package), &length) != 0 || !replays(package, length))
        return 176;
    if (source_key("nat", recursive_enum_fold_successor, package,
                   sizeof(package), &length) != 0 || !replays(package, length))
        return 175;
    if (source_key("nat", recursive_enum_fold_parent,
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 8)
        return 174;
    if (source_key("nat", recursive_enum_fold_capture,
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 173;
    if (source_key("nat", recursive_enum_fold_first_self,
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 172;
    if (source_key("nat", recursive_enum_fold_inner_child,
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 8)
        return 171;
    if (source_key("nat", recursive_enum_fold_inner_outer,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 170;
    if (source_key("nat", recursive_enum_fold_accumulator,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 169;
    if (source("Other = #{ X; }; Tree = #{ End;"
               "Fork(left : Tree) (right : Tree); };"
               "Tree.Fork Tree.End (Tree.Fork Tree.End Tree.End)",
               package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 241;
    if (source_key("nat", "Nat=.nat;Tree = #{ End;"
                   "Node(left : Tree) (value : Nat) (right : Tree); };"
                   "Tree.Node Tree.End 7 Tree.End",
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 242;
    if (source_three("b", "l", "n", "U8=.b;List=.l;Nat=.n;"
                     "Tree = #{ Leaf(value : U8);"
                     "Fork(left : Tree) (right : Tree); };"
                     "Tree.Fork (Tree.Leaf 7) (Tree.Leaf 9)",
                     package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 247;
    if (source("Tree = #{ End; Node(child : Tree); }; Tree.Node 3",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 243;
    if (source("Tree = #{ End; Node(child : Tree); };"
               "^ Tree.End { End => Tree.End; Node c => c; }",
               package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 244;
    // DECISION(2027-01-01): These enum-bearing arrow forms report unsupported. Why: the source subset rejects them before ordinary type checking. Rejected: expecting code 7 (the baseline reports 2).
    if (source("T = \\ (x : #{ End; Node(c : T); })"
               " -> $ { 0 } = $ { 0 };",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 245;
    if (source("Tree = #{ End; Node(child : Tree); } -> $ { 0 };",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 246;
    if (source_key("nat", enum_fields_alias_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 211;
    if (source_key("nat", enum_fields_match_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 216;
    if (source_key("nat", enum_fields_match_swapped_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 217;
    if (source_key("nat", enum_fields_match_single_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 219;
    if (source_key("nat", enum_fields_match_outer_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 221;
    if (source_key("nat", enum_fields_match_recursive_source,
                   package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 222;
    if (source_key("nat", "Nat=.nat;Row = #{ Name (a : Nat) (b : Nat); };"
                   "pick = \\ (r : Row) -> Nat = ^ r { Name x => x; };"
                   "pick (Row.Name 3)", answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 212;
    if (source_key("nat", "Nat=.nat;Row = #{ Name (a : Nat); };"
                   "pick = \\ (r : Row) -> Nat = ^ r { Name x y => x; };"
                   "pick (Row.Name 3)", answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 218;
    if (source_key("nat", "Nat=.nat;Row = #{ Apply; Name (a : Nat); };"
                   "pick = \\ (r : Row) -> Nat = ^ r { Apply => 0;"
                   "Name x => Row.Name x; };pick (Row.Name 3)",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 220;
    if (source("Bad = #{ Some(value : $ { 0 }); }; Bad",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 188;
    if (source("Outer = #{ Name (row : #{ Inner; }); }; Outer",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 213;
    if (source("Bad = #{ Some : Nat -> Bad; }; Bad",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 191;
    if (source(enum_under_binder_source, answer,
               sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 189;
    if (source_key("nat", "Nat=.nat;\\ (y : Nat) "
                   "(x : #{ A; }) -> Nat = y",
                   answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 215;
    return 0;
}

#if defined(SIGMAL_PROOF_OUTPUT)
int main(int argc, char **argv) {
    uint8_t package[4096];
    char deep_arrow[512], deep_lambda[512];
    size_t length = 0;
    const char *text = identity_source;
    const char *key = "";
    int two = 0, byte = 0, three = 0, bool_mode = 0;
    if (argc == 2 && strcmp(argv[1], "shifted") == 0)
        text = shifted_source;
    else if (argc == 2 && strcmp(argv[1], "interior") == 0)
        text = interior_source;
    else if (argc == 2 && strcmp(argv[1], "result-arrow") == 0)
        text = result_arrow_source;
    else if (argc == 2 && strcmp(argv[1], "definition") == 0)
        text = definition_source;
    else if (argc == 2 && strcmp(argv[1], "applied-definition") == 0)
        text = applied_definition_source;
    else if (argc == 2 && strcmp(argv[1], "aliases") == 0)
        text = aliases_source;
    else if (argc == 2 && strcmp(argv[1], "levels") == 0)
        text = levels_source;
    else if (argc == 2 && strcmp(argv[1], "empty-definition") == 0)
        text = empty_definition_source;
    else if (argc == 2 && strcmp(argv[1], "named-codomain") == 0)
        text = named_codomain_source;
    else if (argc == 2 && strcmp(argv[1], "nat-definition") == 0) {
        text = nat_definition_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "local-block") == 0) {
        text = local_block_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "shadowed-name") == 0)
        text = shadowed_name;
    else if (argc == 2 && strcmp(argv[1], "record-projection") == 0)
        text = record_projection_source;
    else if (argc == 2 && strcmp(argv[1], "record-shadow") == 0)
        text = record_shadow_source;
    else if (argc == 2 && strcmp(argv[1], "record-value") == 0) {
        text = record_value_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "record-value-open") == 0)
        text = record_value_open_source;
    else if (argc == 2 && strcmp(argv[1], "record-call-goal") == 0) {
        text = record_call_goal_source;
        byte = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "record-local-goal") == 0) {
        text = record_local_goal_source;
        byte = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "bool-match") == 0) {
        text = bool_match_source;
        key = "bool";
        bool_mode = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "final-application") == 0) {
        text = final_application_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "applied-body") == 0) {
        text = applied_body_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "poly-nat") == 0) {
        text = poly_nat_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "byte-list") == 0) {
        text = byte_source;
        byte = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "three-key") == 0) {
        text = three_key_source;
        three = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "enum-fields-exe") == 0) {
        text = enum_fields_exe_source;
        three = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "enum-byte-field") == 0) {
        text = enum_byte_field_source;
        three = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "enum-mixed-fields") == 0) {
        text = enum_mixed_fields_source;
        three = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "enum-left") == 0)
        text = enum_left_source;
    else if (argc == 2 && strcmp(argv[1], "enum-right") == 0)
        text = enum_right_source;
    else if (argc == 2 && strcmp(argv[1], "enum-three") == 0)
        text = enum_three_source;
    else if (argc == 2 && strcmp(argv[1], "enum-alias") == 0)
        text = enum_alias_source;
    else if (argc == 2 && strcmp(argv[1], "enum-match-zero") == 0) {
        text = enum_match_zero_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "enum-match-swapped") == 0) {
        text = enum_match_swapped_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "enum-match-lambda") == 0) {
        text = enum_match_lambda_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "enum-match-open") == 0) {
        text = enum_match_open_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "enum-match-recursive") == 0) {
        text = enum_match_recursive_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "enum-match-one") == 0) {
        text = enum_match_one_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "enum-match-three") == 0) {
        text = enum_match_three_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "enum-match-three-type") == 0) {
        text = enum_match_three_type_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "enum-match-three-recursive") == 0) {
        text = enum_match_three_recursive_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "enum-match-four") == 0) {
        text = enum_match_four_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "nat-match-base-lambda") == 0) {
        text = nat_match_base_lambda_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "enum-list") == 0) {
        text = enum_list_source;
        two = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "enum-fields") == 0) {
        text = enum_fields_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "recursive-enum") == 0)
        text = recursive_enum_source;
    else if (argc == 2 && strcmp(argv[1], "recursive-enum-asymmetric") == 0) {
        text = recursive_enum_asymmetric_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "recursive-enum-match") == 0)
        text = recursive_enum_match_source;
    else if (argc == 2 && strcmp(argv[1], "recursive-enum-match-two") == 0)
        text = recursive_enum_match_two_source;
    else if (argc == 2 && strcmp(argv[1], "recursive-enum-match-mixed") == 0) {
        text = recursive_enum_match_mixed_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "recursive-enum-match-outer-type") == 0)
        text = recursive_enum_match_outer_type;
    else if (argc == 2 && strcmp(argv[1], "recursive-enum-fold-left") == 0) {
        text = recursive_enum_fold_left;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "recursive-enum-fold-right") == 0) {
        text = recursive_enum_fold_right;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "recursive-enum-fold-successor") == 0) {
        text = recursive_enum_fold_successor;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "recursive-enum-fold-open") == 0) {
        text = recursive_enum_fold_open;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "recursive-enum-fold-inner-outer") == 0) {
        text = recursive_enum_fold_inner_outer;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "recursive-enum-fold-accumulator") == 0) {
        text = recursive_enum_fold_accumulator;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "enum-fields-alias") == 0) {
        text = enum_fields_alias_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "enum-fields-match") == 0) {
        text = enum_fields_match_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "enum-fields-match-swapped") == 0) {
        text = enum_fields_match_swapped_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "enum-fields-match-single") == 0) {
        text = enum_fields_match_single_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "enum-fields-match-outer") == 0) {
        text = enum_fields_match_outer_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "enum-fields-match-recursive") == 0) {
        text = enum_fields_match_recursive_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "nat-match") == 0) {
        text = nat_match_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "nat-match-application") == 0) {
        text = nat_match_application_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "nat-match-nested") == 0) {
        text = nat_match_nested_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "nat-match-level") == 0) {
        text = nat_match_level_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "nat-match-outer") == 0) {
        text = nat_match_outer_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "list-identity") == 0) {
        text = list_identity_source;
        two = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "list-match") == 0) {
        text = list_match_source;
        two = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "list-match-tail") == 0) {
        text = list_match_tail_source;
        two = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "list-constructor") == 0) {
        text = list_constructor_source;
        two = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "list-append") == 0) {
        text = list_append_source;
        two = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "byte-append-trailing") == 0) {
        text = byte_append_trailing_source;
        byte = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "list-type-append") == 0) {
        text = list_type_append_source;
        two = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "nat-recursive") == 0) {
        text = nat_recursive_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "nat-trailing") == 0) {
        text = nat_trailing_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "nat-leading-trailing") == 0) {
        text = nat_leading_trailing_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "nat-function-accumulator") == 0) {
        text = nat_function_accumulator_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "list-function-accumulator") == 0) {
        text = list_function_accumulator_source;
        two = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "list-head-accumulator") == 0) {
        text = list_head_accumulator_source;
        two = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "nat-recursive-nested-match") == 0) {
        text = nat_recursive_nested_match_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "nat-recursive-inner-answer") == 0) {
        text = nat_recursive_inner_answer_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "nat-recursive-current-subject") == 0) {
        text = nat_recursive_current_subject_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "list-recursive-nested-match") == 0) {
        text = list_recursive_nested_match_source;
        two = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "nat-recursive-subject") == 0) {
        text = nat_recursive_subject_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "nat-recursive-pi") == 0) {
        text = nat_recursive_pi_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "nat-two-fixed") == 0) {
        text = nat_two_fixed_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "nat-two-fixed-inner") == 0) {
        text = nat_two_fixed_inner_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "nat-two-fixed-inner-two") == 0) {
        text = nat_two_fixed_inner_two_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "nat-two-fixed-generic") == 0) {
        text = nat_two_fixed_generic_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "nat-generic-inner") == 0) {
        text = nat_generic_inner_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "list-generic-inner") == 0) {
        text = list_generic_inner_source;
        two = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "list-generic-inner-two") == 0) {
        text = list_generic_inner_two_source;
        two = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "nat-match-inner-lambda") == 0) {
        text = nat_match_inner_lambda_source;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "list-to-nat") == 0) {
        text = list_to_nat_source;
        two = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "list-repeat") == 0) {
        text = list_repeat_source;
        two = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "list-two-fixed") == 0) {
        text = list_two_fixed_source;
        two = 1;
    }
    else if (argc == 2 && strcmp(argv[1], "nested-arrow") == 0)
        text = nested_arrow_source;
    else if (argc == 2 && strcmp(argv[1], "shifted-nested-arrow") == 0)
        text = shifted_nested_arrow_source;
    else if (argc == 2 && strcmp(argv[1], "good-three") == 0)
        text = good_three;
    else if (argc == 2 && strcmp(argv[1], "top-sort") == 0)
        text = top_sort_source;
    else if (argc == 2 && strcmp(argv[1], "deep-arrow") == 0) {
        fill_deep_arrow(deep_arrow);
        text = deep_arrow;
        key = "nat";
    }
    else if (argc == 2 && strcmp(argv[1], "deep-lambda") == 0) {
        fill_deep_lambda(deep_lambda);
        text = deep_lambda;
        key = "nat";
    }
    else if (argc != 1 && (argc != 2 || strcmp(argv[1], "identity") != 0))
        return 7;
#ifdef SIGMAL_SOURCE_OUTPUT
    (void)package;
    (void)length;
    (void)key;
    (void)two;
    (void)byte;
    (void)three;
    (void)bool_mode;
    return fwrite(text, 1, strlen(text), stdout) == strlen(text) ? 0 : 6;
#else
    if ((three ? source_three("b", "l", "n", text, package,
                             sizeof(package), &length)
               : byte ? source_two_tag(3, "b", "l", text, package,
                             sizeof(package), &length)
              : two ? source_two("nat", "list", text, package,
                          sizeof(package), &length)
             : source_key_tag(bool_mode ? 7 : 0, key, text, package,
                          sizeof(package), &length)) != 0)
        return 5;
    return fwrite(package, 1, length, stdout) == length ? 0 : 6;
#endif
}
#elif !defined(SIGMAL_WASM)
int main(void) { return check_dependent_source(); }
#endif
