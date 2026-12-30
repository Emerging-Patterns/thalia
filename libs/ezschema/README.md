# ezschema

Typed values and their JSON for [Bend 2](https://github.com/bendlang/bend). Declare a shape once to get the type of its values, a function that makes them, their JSON, checks that tell everything that is wrong, and a JSON schema.

See [docs/reference.md](docs/reference.md) for the full API.

## Install

### Bend (without ez)

Under construction.

### With ez

Start a project with [`ez`](https://github.com/Emerging-Patterns/ez), and add ezschema:

```bash
git init myapp && cd myapp
ez init myapp
git add -A
ez add Emerging-Patterns/thalia --package ezschema
```

For each package `ez add` prints the line that imports it, `import 0x<hash>/main.bend as Main`. The hash is that of the version you added, so there is no name that stays the same: copy the line, and give it your own name after `as`. `ez lock --upgrade` rewrites these lines when you move to a newer version.

## Usage

Put this in `main.bend`, with the lines `ez add` printed in place of those with `0x...`:

```bend
import Base
import 0x.../main.bend as E  # the line ez add printed for ezschema

# a book on a shelf
def book() -> E.Shape():
  E.named("Book", E.record([
    E.field("title", E.text()),
    E.needed("pages", "without the cover", E.between(1, 5000)),
    E.or("lent", "", E.flag(), False{})]))

# the text of a book's JSON
def dune() -> String:
  E.print(book(), E.make(book())("title", "Dune", "pages", 412, "lent", True{}))

# what was read of a book, or all that is wrong with it
def told(got: E.Read(E.Of(book()))) -> String:
  match got:
    case Done{(title, (pages, _lent))}:
      title ++ ", " ++ U32.show(pages) ++ " pages"
    case Fail{errors}:
      E.print(E.list(E.any()), errors)

def main() -> IO(Unit):
  do IO<Unit>:
    _a : Unit <- IO.print(dune())
    _b : Unit <- IO.print(told(E.parse(book(), "{\"title\":\"Emma\",\"pages\":474}")))
    IO.print(told(E.parse(book(), "{\"title\":\"Emma\",\"pages\":0}")))
```

```bash
git add -A
ez lock
ez build
./bin/myapp.out
```

It prints:

```
{"title":"Dune","pages":412,"lent":true}
Emma, 474 pages
[{"type":"greater_than_equal","loc":["pages"],"msg":"Input should be greater than or equal to 1","input":0,"ctx":{"ge":1}}]
```
