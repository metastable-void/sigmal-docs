%{
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static char **tokens;
static int next_token;
static int *after_close;
static int pattern_prefix;
static int starts_pattern(int index);
static int yylex(void);
static void yyerror(const char *message);
static const char *key_name(int index);
%}
%token NAME ATOM ARROW ARM_ARROW WILDCARD NOMINAL_RECORD NOMINAL_INDUCTIVE
%token BIND_PATTERN
/* Shift the opener when it can complete one of these prefixes. */
%nonassoc BARE_PREFIX
%nonassoc '{' '('
%start body
%%
body
    : at_body_item item
    ;
at_body_item
    : /* empty */ {
          int index = yychar > 0 ? next_token - 1 : next_token;
          if (starts_pattern(index)) {
              if (yychar > 0) {
                  next_token = index;
                  yyclearin;
              }
              pattern_prefix = 1;
          }
      }
    ;
item
    : /* empty */
    | expression
    | definition body
    ;
definition
    : named_key '=' expression ';' { printf("define %s\n", key_name($1)); }
    | named_key ':' annotation '=' { puts("binding annotation"); }
      expression ';' { printf("define %s\n", key_name($1)); }
    | '_' '=' expression ';' { puts("discard value"); }
    | underscore_group '=' expression ';' { puts("register default"); }
    | BIND_PATTERN '&' '{' WILDCARD '}' '=' expression ';' { puts("open fields"); }
    | BIND_PATTERN '&' '{' selections end_field '}' '=' expression ';' { puts("bind selected fields"); }
    | BIND_PATTERN key '(' binding_fields ')' '=' expression ';' {
          printf("bind constructor %s\n", key_name($2));
      }
    ;
selections
    : selection
    | selections ';' selection
    ;
selection
    : named_key { printf("select %s\n", key_name($1)); }
    | key '=' named_key { printf("select %s as %s\n", key_name($1), key_name($3)); }
    | key '=' '_' { printf("discard selected %s\n", key_name($1)); }
    ;
binding_fields
    : /* empty */
    | field_binders
    ;
expression
    : spine
    | spine ARROW expression { puts("arrow"); }
    | abstraction
    | spine abstraction { puts("apply"); }
    ;
annotation
    : spine
    | spine ARROW annotation { puts("arrow"); }
    | product
    | spine product { puts("apply"); }
    ;
abstraction
    : product
    | product '=' expression { puts("attach body"); }
    | decrease_head annotation '=' expression { puts("attach body"); }
    ;
decrease_head
    : '\\' binders '^' '(' named_key '=' expression ')' ARROW {
          printf("decrease binder %s after %d parameters\n", key_name($5), $2);
      }
    ;
product
    : '\\' binders ARROW annotation { printf("function type %d\n", $2); }
    ;
binders
    : binder { $$ = 1; }
    | binders binder { $$ = $1 + 1; }
    ;
binder
    : '(' named_key ':' expression ')' { printf("parameter %s\n", key_name($2)); }
    | '(' '_' ':' expression ')' { puts("unnamed parameter"); }
    ;
spine
    : first
    | spine argument { puts("apply"); }
    ;
first
    : argument
    | rooted
    | hole_application
    ;
rooted
    : '.' key { printf("root field %s\n", key_name($2)); } projections
    ;
argument
    : atom projections
    ;
projections
    : /* empty */
    | projections '.' key { printf("field %s\n", key_name($3)); }
    ;
atom
    : closed_atom
    | '{' { puts("begin block"); } body '}' { puts("block"); }
    ;
closed_atom
    : ordinary_key { printf("name %s\n", key_name($1)); }
    | '_' %prec BARE_PREFIX { puts("hole"); }
    | site
    | ATOM { printf("atom %s\n", tokens[$1] + 2); }
    | '(' expression ')'
    | '$' '{' expression '}' { puts("universe"); }
    | record
    | '#' constructor_body { printf("inductive %d\n", $2); }
    | NOMINAL_RECORD identity record_type_body { printf("nominal record %d\n", $3); }
    | NOMINAL_INDUCTIVE identity constructor_body { printf("nominal inductive %d\n", $3); }
    | match
    ;
/* Only '=' at a body boundary makes the group a default registration.
   In an application, projections belong to the parenthesized argument. */
hole_application
    : underscore_group projections { puts("apply with hole as callee"); }
    ;
underscore_group
    : '_' '(' expression ')'
    ;
key
    : named_key
    | '_'
    ;
named_key
    : ordinary_key
    | '^'
    | NOMINAL_RECORD
    | NOMINAL_INDUCTIVE
    ;
ordinary_key
    : NAME
    | '#' %prec BARE_PREFIX
    | '&' %prec BARE_PREFIX
    | '$' %prec BARE_PREFIX
    | '@' %prec BARE_PREFIX
    | '@' '{' expression '}' { puts("computed key"); $$ = -1; }
    ;
site
    : '@' '{' '}' { puts("local symbol site"); }
    ;
identity
    : key { printf("identity key %s\n", key_name($1)); }
    | site
    | '{' '}' { puts("local symbol site"); }
    ;
record
    : '&' record_type_body {
          if ($2 == 0)
              puts("empty record");
          else
              printf("record type %d\n", $2);
      }
    | '&' '{' values end_field '}' { printf("record value %d\n", $3); }
    ;
record_type_body
    : '{' '}' { $$ = 0; }
    | '{' types end_field '}' { $$ = $2; }
    ;
constructor_body
    : '{' constructors '}' { $$ = $2; }
    ;
constructors
    : /* empty */ { $$ = 0; }
    | constructors constructor ';' { $$ = $1 + 1; }
    ;
constructor
    : key ':' expression { printf("constructor signature %s\n", key_name($1)); }
    | key { printf("constructor %s 0\n", key_name($1)); }
    | key binders { printf("constructor %s %d\n", key_name($1), $2); }
    ;
values
    : value_field { $$ = 1; }
    | values ';' value_field { $$ = $1 + 1; }
    ;
value_field
    : key '=' expression { printf("value field %s\n", key_name($1)); }
    ;
types
    : type_field { $$ = 1; }
    | types ';' type_field { $$ = $1 + 1; }
    ;
type_field
    : key ':' expression { printf("type field %s\n", key_name($1)); }
    ;
end_field
    : /* empty */
    | ';'
    ;
match
    : '^' header '{' arms '}' { printf("match %d\n", $4); }
    | '^' header ':' header '{' arms '}' { printf("match with motive %d\n", $6); }
    ;
arms
    : /* empty */ { $$ = 0; }
    | arms pattern ARM_ARROW expression ';' { puts("arm"); $$ = $1 + 1; }
    ;
pattern
    : key { printf("pattern %s\n", key_name($1)); }
    | key '(' field_binders ')' { printf("pattern %s\n", key_name($1)); }
    ;
field_binders
    : field_binder
    | field_binders ',' field_binder
    ;
field_binder
    : named_key { printf("bind field %s\n", key_name($1)); }
    | '_' { puts("unnamed field"); }
    ;
/* At this depth a bare opening brace starts the arms. A delimited
   subexpression, including a nested match, still has its own contents. */
header
    : header_spine
    | header_spine ARROW header { puts("arrow"); }
    | header_abstraction
    | header_spine header_abstraction { puts("apply"); }
    ;
header_annotation
    : header_spine
    | header_spine ARROW header_annotation { puts("arrow"); }
    | header_product
    | header_spine header_product { puts("apply"); }
    ;
header_abstraction
    : header_product
    | header_product '=' header { puts("attach body"); }
    | decrease_head header_annotation '=' header { puts("attach body"); }
    ;
header_product
    : '\\' binders ARROW header_annotation { printf("function type %d\n", $2); }
    ;
header_spine
    : rooted
    | hole_application
    | header_argument
    | header_spine header_argument { puts("apply"); }
    ;
header_argument
    : closed_atom projections
    ;
%%
static const char *key_name(int index) {
    if (index < 0)
        return "<computed>";
    const char *s = tokens[index];
    return strncmp(s, "n:", 2) == 0 ? s + 2 : s;
}

/* The grammar checks nesting. For lookahead, each pending closer links
   to the next unmatched closer of the same kind on its right. */
static void index_groups(int count, const char *open, const char *close) {
    int pending = -1;
    for (int i = count - 1; i >= 0; --i) {
        if (strcmp(tokens[i], close) == 0) {
            after_close[i] = pending;
            pending = i;
        } else if (strcmp(tokens[i], open) == 0) {
            int closer = pending;
            if (closer >= 0)
                pending = after_close[closer];
            after_close[i] = closer < 0 ? -1 : closer + 1;
        }
    }
}

/* Only a block or unit item can start a destructuring definition. */
static int starts_pattern(int i) {
    const char *s = tokens[i];
    if (!s || !tokens[i + 1])
        return 0;
    int next = i + 1;
    if (strcmp(s, "&") == 0 && strcmp(tokens[next], "{") == 0) {
        next = after_close[next];
    } else {
        if (strcmp(s, "@") == 0 && strcmp(tokens[next], "{") == 0)
            next = after_close[next];
        else if (strncmp(s, "n:", 2) != 0 && strcmp(s, "&@") != 0 &&
                 strcmp(s, "#@") != 0 &&
                 !(s[0] && !s[1] && strchr("#&$@^", s[0])))
            return 0;
        if (next < 0 || !tokens[next] || strcmp(tokens[next], "(") != 0)
            return 0;
        next = after_close[next];
    }
    return next >= 0 && tokens[next] && strcmp(tokens[next], "=") == 0;
}

/* The caller supplies classified tokens, one per argument. */
static int yylex(void) {
    if (pattern_prefix) {
        pattern_prefix = 0;
        return BIND_PATTERN;
    }
    const char *s = tokens[next_token];
    if (s == NULL)
        return 0;
    yylval = next_token++;
    if (strncmp(s, "n:", 2) == 0)
        return NAME;
    if (strncmp(s, "a:", 2) == 0)
        return ATOM;
    if (strcmp(s, "->") == 0)
        return ARROW;
    if (strcmp(s, "=>") == 0)
        return ARM_ARROW;
    if (strcmp(s, "&@") == 0)
        return NOMINAL_RECORD;
    if (strcmp(s, "#@") == 0)
        return NOMINAL_INDUCTIVE;
    if (strcmp(s, "...") == 0)
        return WILDCARD;
    if (s[0] != '\0' && s[1] == '\0' && strchr("\\().:=;{}&,^$@#_", s[0]) != NULL)
        return (unsigned char)s[0];
    fprintf(stderr, "unknown fixture token: %s\n", s);
    exit(2);
}

static void yyerror(const char *message) {
    fprintf(stderr, "%s\n", message);
}

int main(int argc, char **argv) {
    tokens = argv + 1;
    after_close = calloc((size_t)argc, sizeof(*after_close));
    if (!after_close) {
        fputs("out of memory\n", stderr);
        return 2;
    }
    index_groups(argc - 1, "(", ")");
    index_groups(argc - 1, "{", "}");
    int result = yyparse();
    free(after_close);
    return result;
}
