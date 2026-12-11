%{
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static char **tokens;
static int next_token;
static int yylex(void);
static void yyerror(const char *message);
%}
%token NAME ATOM ARROW
%start input
%%
input
    : expression
    | NAME ':' annotation '=' expression ';' { printf("define %s\n", tokens[$1] + 2); }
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
    ;
product
    : '\\' binders ARROW annotation { printf("function type %d\n", $2); }
    ;
binders
    : binder { $$ = 1; }
    | binders binder { $$ = $1 + 1; }
    ;
binder
    : '(' NAME ':' expression ')' { printf("parameter %s\n", tokens[$2] + 2); }
    ;
spine
    : first
    | spine argument { puts("apply"); }
    ;
first
    : argument
    | rooted
    ;
rooted
    : '.' NAME { printf("root field %s\n", tokens[$2] + 2); }
    | rooted '.' NAME { printf("field %s\n", tokens[$3] + 2); }
    ;
argument
    : atom
    | argument '.' NAME { printf("field %s\n", tokens[$3] + 2); }
    ;
atom
    : NAME { printf("name %s\n", tokens[$1] + 2); }
    | ATOM { printf("atom %s\n", tokens[$1] + 2); }
    | '(' expression ')'
    ;
%%
/* The caller supplies classified tokens, one per argument. A complete
   delimited construct can stand in for an atom or a computed name here. */
static int yylex(void) {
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
    if (s[0] != '\0' && s[1] == '\0' && strchr("\\().:=;", s[0]) != NULL)
        return (unsigned char)s[0];
    fprintf(stderr, "unknown fixture token: %s\n", s);
    exit(2);
}

static void yyerror(const char *message) {
    fprintf(stderr, "%s\n", message);
}

int main(int argc, char **argv) {
    (void)argc;
    tokens = argv + 1;
    return yyparse();
}
