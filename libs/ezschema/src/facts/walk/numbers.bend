# A number as the walk passes it is a word the reader reads as that number, and
# what the walk makes of it is what its text is read as.
import Base
import ezjson@1.13.0.0/main.bend as Json
import ezjson@1.13.0.0/src/lex.bend as Lex
import ezjson@1.13.0.0/src/octets.bend as Octets
import ezjson@1.13.0.0/src/read.bend as Read
import ezjson@1.13.0.0/src/utf8.bend as Utf8
import ezjson@1.13.0.0/src/value.bend as V
import ezjson@1.13.0.0/src/facts/octets.bend as Facts
import ezjson@1.13.0.0/src/facts/octets/held.bend as Held
import ezjson@1.13.0.0/src/facts/octets/plain.bend as Run
import ../../walk.bend as Walk
import ../../number.bend as N
import ../../quick.bend as Quick
import ../../shape.bend as S
import ../../facts/bools.bend as Bools
import ../../facts/text.bend as Text
import ./reader.bend as R
import ./words.bend as W

# --- what a number read comes to ---

# the value, when there was one, is what the text passed is read as
def Numbered(  # noqa: L001 only proofs read it
  -A: Data,
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  -leaf: String -> Maybe<&2, A>,
  out: Walk.Out<A>
) -> Type:
  match out:
    case Walk.Out{Walk.Cur{words, +l, +a}, got}:
      {words == Held.held(tree) : Array<U32>} & Worded(A, tree, left, at, l, a, leaf, got)

# of the value there was
def Worded(  # noqa: L001 only proofs read it
  -A: Data,
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +l: Nat,
  +a: U32,
  -leaf: String -> Maybe<&2, A>,
  got: Maybe<&2, A>
) -> Type:
  match got:
    case None{}:
      Unit
    case Some{+v}:
      &o: U32 -> &r: List<&2, U32> ->
        {R.view(tree, left, at) == List.append(&2, U32, o <> r, R.view(tree, l, a)) : List<&2, U32>} &
        W.Wordy(o <> r) &
        {V.num.ok(Utf8.text(o <> r)) == True{} : Bool} &
        {leaf(Utf8.text(o <> r)) == Some{v} : Maybe<&2, A>}

# --- the digits ---

# whether the walk takes an octet as a digit
def digit_on(+o: U32) -> Bool:  # noqa: L001 only proofs read it
  Walk.ascii(o, Bool.and(U32.is_lt(U32.sub(o, 48), 10), V.num.ok.digit(o)))

# whether it takes it as the first digit of a number that isn't 0
def lead_on(+o: U32) -> Bool:  # noqa: L001 only proofs read it
  Walk.ascii(o, Bool.and(U32.is_lt(U32.sub(o, 48), 10), V.num.ok.lead(o)))

# every octet is a digit
def Digits(octets: List<&2, U32>) -> Data:  # noqa: L001 only proofs read it
  match octets:
    case Nil{}:
      Unit
    case Con{+o, rest}:
      Sigma<&2, &2, {digit_on(o) == True{} : Bool}, _ => Digits(rest)>

# the number the digits make, after those read before
def sizes(octets: List<&2, U32>, size: N.Size) -> N.Size:  # noqa: L001 only proofs read it
  match octets:
    case Nil{}:
      size
    case Con{o, rest}:
      sizes(rest, N.more(size, U32.to_nat(U32.sub(o, 48))))

# whether any digit was read
def filled(some: Bool, octets: List<&2, U32>) -> Bool:  # noqa: L001 only proofs read it
  match octets:
    case Nil{}:
      some
    case Con{_, _}:
      True{}

# where the digits end: the words as they were, and what was passed
def Digged(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +some: Bool,
  +acc: N.Size,
  out: Walk.Digs
) -> Type:
  match out:
    case Walk.Digs{Walk.Cur{words, +l, +a}, ok, +size}:
      {words == Held.held(tree) : Array<U32>} &
      (&ds: List<&2, U32> ->
        {R.view(tree, left, at) == List.append(&2, U32, ds, R.view(tree, l, a)) : List<&2, U32>} &
        Digits(ds) &
        {size == sizes(ds, acc) : N.Size} &
        {ok == filled(some, ds) : Bool})

# once one digit is read, one was
def filled_more(
  +ok: Bool,
  ds: List<&2, U32>,
  e: {ok == filled(True{}, ds) : Bool}
) -> {ok == True{} : Bool}:
  match ds:
    case Nil{}:
      e
    case Con{_, _}:
      e

# one digit before those after it
def digits.more(
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +some: Bool,
  +acc: N.Size,
  e: {digit_on(Held.octet(tree, at)) == True{} : Bool},
  out: Walk.Digs,
  rest: Digged(tree, left, U32.add(at, 1), True{},  # noqa: S003
    N.more(acc, U32.to_nat(U32.sub(Held.octet(tree, at), 48))), out)
) -> Digged(tree, 1n+left, at, some, acc, out):
  match out:
    case Walk.Digs{Walk.Cur{words, +l, +a}, ok, +size}:
      (same, more) = rest
      (+ds, p1) = more
      (split, p2) = p1
      (+digits, p3) = p2
      (+sized, oks) = p3
      +o = Held.octet(tree, at)
      (same, (o <> ds, (
        Equal.cong(List<&2, U32>, List<&2, U32>, xs => o <> xs, R.view(tree, left, U32.add(at, 1)),
          List.append(&2, U32, ds, R.view(tree, l, a)), split),
        ((e, digits), (sized, filled_more(ok, ds, oks))))))

# the digits from a place, by whether the octet there is one
def digits.loop(
  left: Nat,
  +tree: Held.Tree,
  +at: U32,
  +some: Bool,
  +acc: N.Size,
  on: Bool,
  e: {digit_on(Held.octet(tree, at)) == on : Bool}
) -> Digged(tree, left, at, some, acc,
  Walk.digits.go(left, Walk.Digit{Held.held(tree), U32.sub(Held.octet(tree, at), 48), on}, at, some,
    acc)):
  match left on:
    case 0n _:
      ({==}, (Nil{}, ({==}, (Unit{}, ({==}, {==})))))
    case 1n+_ False{}:
      ({==}, (Nil{}, ({==}, (Unit{}, ({==}, {==})))))
    case 1n+(+n) True{}:
      +o = Held.octet(tree, at)
      +next = U32.add(at, 1)
      +more = N.more(acc, U32.to_nat(U32.sub(o, 48)))
      %Held.peek_same(tree, next) :
        Digged(tree, 1n+n, at, some, acc, Walk.digits.go(n, Walk.mark.digit(_), next, True{}, more))
      digits.more(tree, n, at, some, acc, e,
        Walk.digits.go(n, Walk.mark.digit((Held.held(tree), Held.octet(tree, next))), next, True{}, more),
        digits.loop(n, tree, next, True{}, more, digit_on(Held.octet(tree, next)), {==}))

# --- what digits are ---

# an ASCII octet
def digit_ascii(+o: U32, e: {digit_on(o) == True{} : Bool}) -> {U32.is_lt(o, 128) == True{} : Bool}:
  Bools.left(U32.is_lt(o, 128), Bool.and(U32.is_lt(U32.sub(o, 48), 10), V.num.ok.digit(o)), e)

# below 10 from '0'
def digit_ten(+o: U32, e: {digit_on(o) == True{} : Bool}) ->  # noqa: S003
  {U32.is_lt(U32.sub(o, 48), 10) == True{} : Bool}:
  Bools.left(U32.is_lt(U32.sub(o, 48), 10), V.num.ok.digit(o),
    Bools.right(U32.is_lt(o, 128), Bool.and(U32.is_lt(U32.sub(o, 48), 10), V.num.ok.digit(o)), e))

# a digit as ezjson's check has it
def digit_okd(+o: U32, e: {digit_on(o) == True{} : Bool}) -> {V.num.ok.digit(o) == True{} : Bool}:
  Bools.right(U32.is_lt(U32.sub(o, 48), 10), V.num.ok.digit(o),
    Bools.right(U32.is_lt(o, 128), Bool.and(U32.is_lt(U32.sub(o, 48), 10), V.num.ok.digit(o)), e))

# the first digit is below 10 from '0'
def lead_ten(+o: U32, e: {lead_on(o) == True{} : Bool}) ->  # noqa: S003
  {U32.is_lt(U32.sub(o, 48), 10) == True{} : Bool}:
  Bools.left(U32.is_lt(U32.sub(o, 48), 10), V.num.ok.lead(o),
    Bools.right(U32.is_lt(o, 128), Bool.and(U32.is_lt(U32.sub(o, 48), 10), V.num.ok.lead(o)), e))

# a digit is a character of a word
def digit_kind(
  +o: U32,
  e: {U32.is_lt(U32.sub(o, 48), 10) == True{} : Bool}
) -> {Read.kind(o) == Lex.COther{} : Lex.Class}:
  W.wordy(o, c => U32.is_lt(U32.sub(c, 48), 10), e, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==},
    {==}, {==})

# digits are a word's characters
def digits_wordy(ds: List<&2, U32>, digits: Digits(ds)) -> W.Wordy(ds):  # noqa: L001 only proofs read it
  match ds:
    case Nil{}:
      Unit{}
    case Con{+o, rest}:
      (+d, more) = digits
      (digit_ascii(o, d), (digit_kind(o, digit_ten(o, d)), digits_wordy(rest, more)))

# the text of digits says their number
def digits_say(
  ds: List<&2, U32>,
  digits: Digits(ds),
  +size: N.Size
) -> {N.number(Utf8.text(ds), size) == sizes(ds, size) : N.Size}:
  match ds:
    case Nil{}:
      {==}
    case Con{+o, +rest}:
      (+d, more) = digits
      %Equal.sym(String, Utf8.text(o <> rest), SCon{Chr{o}, Utf8.text(rest)},
          Facts.text_ascii(o, rest, Equal.sym(Bool, U32.is_lt(o, 128), True{}, digit_ascii(o, d)))) :
        {N.number(_, size) == sizes(o <> rest, size) : N.Size}
      %Equal.sym(Bool, U32.is_lt(U32.sub(o, 48), 10), True{}, digit_ten(o, d)) :
        {N.number.on(Bool.pick(Maybe<&2, Nat>, _, Some{U32.to_nat(U32.sub(o, 48))}, None{}), size,
          s => N.number(Utf8.text(rest), s)) == sizes(o <> rest, size) : N.Size}
      digits_say(rest, more, N.more(size, U32.to_nat(U32.sub(o, 48))))

# digits after a digit keep the text a JSON number
def digits_ok(
  ds: List<&2, U32>,
  digits: Digits(ds)
) -> {V.num.ok.go(Utf8.text(ds), V.NDig{}) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{+o, +rest}:
      (+d, more) = digits
      %Equal.sym(String, Utf8.text(o <> rest), SCon{Chr{o}, Utf8.text(rest)},
          Facts.text_ascii(o, rest, Equal.sym(Bool, U32.is_lt(o, 128), True{}, digit_ascii(o, d)))) :
        {V.num.ok.go(_, V.NDig{}) == True{} : Bool}
      %Equal.sym(Bool, V.num.ok.digit(o), True{}, digit_okd(o, d)) :
        {V.num.ok.go(Utf8.text(rest), V.num.ok.step.body.go(o, True{}, _)) == True{} : Bool}
      digits_ok(rest, more)

# a size that was read
def Known(size: N.Size) -> Data:  # noqa: L001 only proofs read it
  match size:
    case N.Unread{}:
      Empty
    case _:
      Unit

# a size is known whether it holds the number or not
def known_pick(same: Bool, +value: U32) -> Known(Bool.pick(N.Size, same, N.Size{value}, N.Past{})):  # noqa: L001
  match same:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

# a digit more makes a size that was read
def known_more(size: N.Size, +digit: Nat) -> Known(N.more(size, digit)):  # noqa: L001 only proofs read it
  match size:
    case N.Unread{}:
      known_pick(Nat.is_eq(U32.to_nat(U32.from_nat(digit)), digit), U32.from_nat(digit))
    case N.Past{}:
      Unit{}
    case N.Size{+value}:
      +number = Nat.add(Nat.mul(U32.to_nat(value), 10n), digit)
      known_pick(Nat.is_eq(U32.to_nat(U32.from_nat(number)), number), U32.from_nat(number))

# and more digits keep it one
def known_sizes(ds: List<&2, U32>, +size: N.Size, known: Known(size)) -> Known(sizes(ds, size)):  # noqa: L001
  match ds:
    case Nil{}:
      known
    case Con{+o, rest}:
      known_sizes(rest, N.more(size, U32.to_nat(U32.sub(o, 48))), known_more(size, U32.to_nat(U32.sub(o, 48))))

# --- a number's digits ---

# what the digits that were read say of their text
def Said(+tree: Held.Tree, +left: Nat, +at: U32, +l: Nat, +a: U32, +size: N.Size, ok: Bool) -> Type:  # noqa: L001
  match ok:
    case False{}:
      Unit
    case True{}:
      &o: U32 -> &r: List<&2, U32> ->
        {R.view(tree, left, at) == List.append(&2, U32, o <> r, R.view(tree, l, a)) : List<&2, U32>} &
        W.Wordy(o <> r) &
        {N.number(Utf8.text(o <> r), N.Unread{}) == size : N.Size} &
        Known(size) &
        {V.num.ok.go(Utf8.text(o <> r), V.NInt{}) == True{} : Bool} &
        {V.num.ok.go(Utf8.text(o <> r), V.NStart{}) == True{} : Bool}

# where a number's digits end
def Digested(+tree: Held.Tree, +left: Nat, +at: U32, out: Walk.Digs) -> Type:  # noqa: L001 only proofs read it
  match out:
    case Walk.Digs{Walk.Cur{words, +l, +a}, ok, +size}:
      {words == Held.held(tree) : Array<U32>} & Said(tree, left, at, l, a, size, ok)

# what the digits from a first one say
def first_said(  # noqa: L001,S009,S010 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +lt: Nat,
  +ax: U32,
  +ds: List<&2, U32>,
  +digits: Digits(ds),
  +e: {lead_on(Held.octet(tree, at)) == True{} : Bool},
  zero: {U32.is_eq(Held.octet(tree, at), 48) == False{} : Bool},
  split: {R.view(tree, left, U32.add(at, 1)) == List.append(&2, U32, ds,  # noqa: S003
    R.view(tree, lt, ax)) : List<&2, U32>}
) -> Said(tree, 1n+left, at, lt, ax, sizes(ds, N.more(N.Size{0},
  U32.to_nat(U32.sub(Held.octet(tree, at), 48)))),
  True{}):
  +oc = Held.octet(tree, at)
  +ten = lead_ten(oc, e)
  +ascii = {Bools.left(U32.is_lt(oc, 128), Bool.and(U32.is_lt(U32.sub(oc, 48), 10), V.num.ok.lead(oc)), e)
    : {U32.is_lt(oc, 128) == True{} : Bool}}
  +lead = {Bools.right(U32.is_lt(U32.sub(oc, 48), 10), V.num.ok.lead(oc),
    Bools.right(U32.is_lt(oc, 128), Bool.and(U32.is_lt(U32.sub(oc, 48), 10), V.num.ok.lead(oc)), e))
    : {V.num.ok.lead(oc) == True{} : Bool}}
  +text = {Facts.text_ascii(oc, ds, Equal.sym(Bool, U32.is_lt(oc, 128), True{}, ascii))
    : {Utf8.text(oc <> ds) == SCon{Chr{oc}, Utf8.text(ds)} : String}}
  +int = {%Equal.sym(Bool, U32.is_eq(oc, 48), False{}, zero) :
      {V.num.ok.go(Utf8.text(ds), V.num.ok.step.int.go(oc, _)) == True{} : Bool}
    %Equal.sym(Bool, V.num.ok.lead(oc), True{}, lead) :
      {V.num.ok.go(Utf8.text(ds), V.num.ok.step.lead(_)) == True{} : Bool}
    digits_ok(ds, digits) : {V.num.ok.go(Utf8.text(ds), V.num.ok.step.int(oc)) == True{} : Bool}}
  +minus = {W.unlike(oc, 45, c => U32.is_lt(U32.sub(c, 48), 10), ten, {==}, U32.is_eq(oc, 45), {==})
    : {U32.is_eq(oc, 45) == False{} : Bool}}
  (oc, (ds, (
    Equal.cong(List<&2, U32>, List<&2, U32>, xs => oc <> xs, R.view(tree, left, U32.add(at, 1)),
      List.append(&2, U32, ds, R.view(tree, lt, ax)), split),
    ((ascii, (digit_kind(oc, ten), digits_wordy(ds, digits))), (
    %Equal.sym(String, Utf8.text(oc <> ds), SCon{Chr{oc}, Utf8.text(ds)}, text) :
      {N.number(_, N.Unread{}) == sizes(ds, N.more(N.Size{0}, U32.to_nat(U32.sub(oc, 48)))) : N.Size}
    %Equal.sym(Bool, U32.is_lt(U32.sub(oc, 48), 10), True{}, ten) :
      {N.number.on(Bool.pick(Maybe<&2, Nat>, _, Some{U32.to_nat(U32.sub(oc, 48))}, None{}), N.Unread{},
        s => N.number(Utf8.text(ds), s)) == sizes(ds, N.more(N.Size{0}, U32.to_nat(U32.sub(oc, 48)))) : N.Size}
    digits_say(ds, digits, N.more(N.Unread{}, U32.to_nat(U32.sub(oc, 48)))),
    (known_sizes(ds, N.more(N.Size{0}, U32.to_nat(U32.sub(oc, 48))),
      known_more(N.Size{0}, U32.to_nat(U32.sub(oc, 48)))), (
    %Equal.sym(String, Utf8.text(oc <> ds), SCon{Chr{oc}, Utf8.text(ds)}, text) :
      {V.num.ok.go(_, V.NInt{}) == True{} : Bool}
    int,
    %Equal.sym(String, Utf8.text(oc <> ds), SCon{Chr{oc}, Utf8.text(ds)}, text) :
      {V.num.ok.go(_, V.NStart{}) == True{} : Bool}
    %Equal.sym(Bool, U32.is_eq(oc, 45), False{}, minus) :
      {V.num.ok.go(Utf8.text(ds), V.num.ok.step.start.go(oc, _)) == True{} : Bool}
    int)))))))

# the first digit of a number that isn't 0 before those after it
def digits.first(
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +eqn: {lead_on(Held.octet(tree, at)) == True{} : Bool},
  zero: {U32.is_eq(Held.octet(tree, at), 48) == False{} : Bool},
  out: Walk.Digs,
  rest: Digged(tree, left, U32.add(at, 1), True{},  # noqa: S003
    N.more(N.Size{0}, U32.to_nat(U32.sub(Held.octet(tree, at), 48))),



    out)
) -> Digested(tree, 1n+left, at, out):
  match out:
    case Walk.Digs{Walk.Cur{words, +l, +a}, ok, +size}:
      (same, more) = rest
      (+ds, p1) = more
      (split, p2) = p1
      (+digits, p3) = p2
      (+sized, oks) = p3
      +o = Held.octet(tree, at)
      (same,
        %Equal.sym(Bool, ok, True{}, filled_more(ok, ds, oks)) : Said(tree, 1n+left, at, l, a, size, _)
        %Equal.sym(N.Size, size, sizes(ds, N.more(N.Size{0}, U32.to_nat(U32.sub(o, 48)))), sized) :
          Said(tree, 1n+left, at, l, a, _, True{})
        first_said(tree, left, at, l, a, ds, digits, eqn, zero, split))

# a number that starts with a 1 to 9, by whether the octet is one
def digits.lead(
  left: Nat,
  +tree: Held.Tree,
  +at: U32,
  zero: {U32.is_eq(Held.octet(tree, at), 48) == False{} : Bool},
  on: Bool,
  e: {lead_on(Held.octet(tree, at)) == on : Bool}
) -> Digested(tree, left, at,
  Walk.digits.go(left, Walk.Digit{Held.held(tree), U32.sub(Held.octet(tree, at), 48), on}, at,
    False{}, N.Size{0})):
  match left on:
    case 0n _:
      ({==}, Unit{})
    case 1n+_ False{}:
      ({==}, Unit{})
    case 1n+(+n) True{}:
      +o = Held.octet(tree, at)
      +next = U32.add(at, 1)
      +more = N.more(N.Size{0}, U32.to_nat(U32.sub(o, 48)))
      %Held.peek_same(tree, next) :
        Digested(tree, 1n+n, at, Walk.digits.go(n, Walk.mark.digit(_), next, True{}, more))
      digits.first(tree, n, at, e, zero,
        Walk.digits.go(n, Walk.mark.digit((Held.held(tree), Held.octet(tree, next))), next, True{}, more),
        digits.loop(n, tree, next, True{}, more, digit_on(Held.octet(tree, next)), {==}))

# the 0 that is a number by itself
def digits.zero(
  +tree: Held.Tree,
  left: Nat,
  +at: U32,
  zero: {U32.is_eq(R.seen.at(tree, left, at), 48) == True{} : Bool}
) -> Digested(tree, left, at, Walk.digits.on(True{},
  Walk.Seen{Held.held(tree), left, at, R.seen.at(tree, left, at)})):
  match left:
    case 0n:
      Empty.absurd(Digested(tree, 0n, at, Walk.digits.on(True{}, Walk.Seen{Held.held(tree), 0n, at, 0})),
        Bools.impossible(zero))
    case 1n+(+n):
      +o = Held.octet(tree, at)
      ({==}, (o, (Nil{}, ({==},
        %Equal.sym(U32, o, 48, Text.number_equal(o, 48, zero)) :
          (W.Wordy([_]) & {N.number(Utf8.text([_]), N.Unread{}) == N.Size{0} : N.Size} & Unit &
            {V.num.ok.go(Utf8.text([_]), V.NInt{}) == True{} : Bool} &
            {V.num.ok.go(Utf8.text([_]), V.NStart{}) == True{} : Bool})
        (({==}, ({==}, Unit{})), ({==}, (Unit{}, ({==}, {==}))))))))

# by whether there is an octet at all
def digits.nonzero(
  +tree: Held.Tree,
  left: Nat,
  +at: U32,
  zero: {U32.is_eq(R.seen.at(tree, left, at), 48) == False{} : Bool}
) -> Digested(tree, left, at,
  Walk.digits.go(left, Walk.mark.lead((Held.held(tree), Held.octet(tree, at))), at, False{},
    N.Size{0})):
  match left:
    case 0n:
      ({==}, Unit{})
    case 1n+(+n):
      digits.lead(1n+n, tree, at, zero, lead_on(Held.octet(tree, at)), {==})

# the digits that stand at a place
def digits_read(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  zero: Bool,
  e: {U32.is_eq(R.seen.at(tree, left, at), 48) == zero : Bool}
) -> Digested(tree, left, at, Walk.digits.on(zero,
  Walk.Seen{Held.held(tree), left, at, R.seen.at(tree, left, at)})):
  match zero:
    case True{}:
      digits.zero(tree, left, at, e)
    case False{}:
      %Held.peek_same(tree, at) :
        Digested(tree, left, at, Walk.digits.go(left, Walk.mark.lead(_), at, False{}, N.Size{0}))
      digits.nonzero(tree, left, at, e)

# --- whole numbers ---

# digits that make a size that was read count as that number
def count_known(
  +txt: String,
  size: N.Size,
  known: Known(size)
) -> {N.count.on(size, txt) == N.count.of(size, False{}) : N.Count}:
  match size:
    case N.Unread{}:
      Empty.absurd({N.count.on(N.Unread{}, txt) == N.count.of(N.Unread{}, False{}) : N.Count}, known)
    case N.Past{}:
      {==}
    case N.Size{_}:
      {==}

# a text whose number was read, and isn't signed, counts as that number
def count_plain(
  +txt: String,
  +size: N.Size,
  said: {N.number(txt, N.Unread{}) == size : N.Size},
  known: Known(size)
) -> {N.count(txt) == N.count.of(size, False{}) : N.Count}:
  %Equal.sym(N.Size, N.number(txt, N.Unread{}), size, said) :
    {N.count.on(_, txt) == N.count.of(size, False{}) : N.Count}
  count_known(txt, size, known)

# the account of a value read from a number's octets, when there is one
def worded(  # noqa: L001,S009 only proofs read it
  -A: Data,
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +l: Nat,
  +a: U32,
  -leaf: String -> Maybe<&2, A>,
  +o: U32,
  +r: List<&2, U32>,
  +split: {R.view(tree, left, at) == List.append(&2, U32, o <> r, R.view(tree, l, a)) : List<&2,  # noqa: S003
    U32>},
  wordy: W.Wordy(o <> r),
  ok: {V.num.ok(Utf8.text(o <> r)) == True{} : Bool},
  value: Maybe<&2, A>,
  e: {leaf(Utf8.text(o <> r)) == value : Maybe<&2, A>}
) -> Worded(A, tree, left, at, l, a, leaf, value):
  match value:
    case None{}:
      Unit{}
    case Some{+v}:
      (o, (r, (split, (wordy, (ok, e)))))

# what the walk makes of a whole number's digits
def whole.done(
  +low: U32,
  +high: Maybe<&2, U32>,
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  digs: Walk.Digs,
  got: Digested(tree, left, at, digs)
) -> Numbered(U32, tree, left, at, txt => Quick.whole(low, high, Some{txt}),
  Walk.whole(low, high, digs)):
  match digs:
    case Walk.Digs{Walk.Cur{words, +l, +a}, False{}, _}:
      (same, _) = got
      (same, Unit{})
    case Walk.Digs{Walk.Cur{words, +l, +a}, True{}, +size}:
      (same, more) = got
      (+o, p1) = more
      (+r, p2) = p1
      (split, p3) = p2
      (wordy, p4) = p3
      (said, p5) = p4
      (+known, p6) = p5
      (int, start) = p6
      (same, worded(U32, tree, left, at, l, a, txt => Quick.whole(low, high, Some{txt}), o, r, split, wordy, start,
        Quick.whole.of(low, high, N.count.of(size, False{})),
        Equal.cong(N.Count, Maybe<&2, U32>, c => Quick.whole.of(low, high, c), N.count(Utf8.text(o <> r)),
          N.count.of(size, False{}), count_plain(Utf8.text(o <> r), size, said, known))))

# the digits of a whole number, wherever they stand
def whole(  # noqa: L001 only proofs read it
  +low: U32,
  +high: Maybe<&2, U32>,
  +tree: Held.Tree,
  +left: Nat,
  +at: U32
) -> Numbered(U32, tree, left, at, txt => Quick.whole(low, high, Some{txt}),
    Walk.whole(low, high, Walk.digits(Walk.Seen{Held.held(tree), left, at,
      R.seen.at(tree, left, at)}))):
  whole.done(low, high, tree, left, at,
    Walk.digits(Walk.Seen{Held.held(tree), left, at, R.seen.at(tree, left, at)}),
    digits_read(tree, left, at, U32.is_eq(R.seen.at(tree, left, at), 48), {==}))

# --- signed numbers ---

# what the walk makes of digits no minus stands before
def signed.plain(
  +low: Maybe<&2, N.Int>,
  +high: Maybe<&2, N.Int>,
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  digs: Walk.Digs,
  got: Digested(tree, left, at, digs)
) -> Numbered(N.Int, tree, left, at, txt => Quick.signed(low, high, Some{txt}),
  Walk.signed.of(False{}, low, high, digs)):
  match digs:
    case Walk.Digs{Walk.Cur{words, +l, +a}, False{}, _}:
      (same, _) = got
      (same, Unit{})
    case Walk.Digs{Walk.Cur{words, +l, +a}, True{}, +size}:
      (same, more) = got
      (+o, p1) = more
      (+r, p2) = p1
      (split, p3) = p2
      (wordy, p4) = p3
      (said, p5) = p4
      (+known, p6) = p5
      (int, start) = p6
      (same, worded(N.Int, tree, left, at, l, a, txt => Quick.signed(low, high, Some{txt}), o, r, split, wordy,
        start, Quick.signed.of(low, high, N.count.of(size, False{})),
        Equal.cong(N.Count, Maybe<&2, N.Int>, c => Quick.signed.of(low, high, c), N.count(Utf8.text(o <> r)),
          N.count.of(size, False{}), count_plain(Utf8.text(o <> r), size, said, known))))

# a minus and digits count as that number below 0
def count_minus(
  +txt: String,
  +size: N.Size,
  said: {N.number(txt, N.Unread{}) == size : N.Size}
) -> {N.count(SCon{'-', txt}) == N.count.of(size, True{}) : N.Count}:
  %said : {N.count(SCon{'-', txt}) == N.count.of(_, True{}) : N.Count}
  {==}

# what the walk makes of digits after a minus
def signed.minus(  # noqa: S010 one case each
  +low: Maybe<&2, N.Int>,
  +high: Maybe<&2, N.Int>,
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  digs: Walk.Digs,
  got: Digested(tree, left, U32.add(at, 1), digs),
  minus: {45 == Held.octet(tree, at) : U32}
) -> Numbered(N.Int, tree, 1n+left, at, txt => Quick.signed(low, high, Some{txt}),
  Walk.signed.of(True{}, low, high, digs)):
  match digs:
    case Walk.Digs{Walk.Cur{words, +l, +a}, False{}, _}:
      (same, _) = got
      (same, Unit{})
    case Walk.Digs{Walk.Cur{words, +l, +a}, True{}, +size}:
      (same, more) = got
      (+o, p1) = more
      (+r, p2) = p1
      (split, p3) = p2
      (wordy, p4) = p3
      (said, p5) = p4
      (+known, p6) = p5
      (int, start) = p6
      +digits = {o <> r : List<&2, U32>}
      +text = {Facts.text_ascii(45, digits, {==})
        : {Utf8.text(45 <> digits) == SCon{'-', Utf8.text(digits)} : String}}
      +after = R.view(tree, left, U32.add(at, 1))
      (same, worded(N.Int, tree, 1n+left, at, l, a, txt => Quick.signed(low, high, Some{txt}), 45, digits,
        %minus : {_ <> after == 45 <> List.append(&2, U32, digits, R.view(tree, l, a)) : List<&2, U32>}
        Equal.cong(List<&2, U32>, List<&2, U32>, xs => 45 <> xs, after,
          List.append(&2, U32, digits, R.view(tree, l, a)), split),
        ({==}, ({==}, wordy)),
        %Equal.sym(String, Utf8.text(45 <> digits), SCon{'-', Utf8.text(digits)}, text) :
          {V.num.ok(_) == True{} : Bool}
        int,
        Quick.signed.of(low, high, N.count.of(size, True{})),
        %Equal.sym(String, Utf8.text(45 <> digits), SCon{'-', Utf8.text(digits)}, text) :
          {Quick.signed(low, high, Some{_}) == Quick.signed.of(low, high, N.count.of(size, True{}))
            : Maybe<&2, N.Int>}
        Equal.cong(N.Count, Maybe<&2, N.Int>, c => Quick.signed.of(low, high, c),
          N.count(SCon{'-', Utf8.text(digits)}), N.count.of(size, True{}),
          count_minus(Utf8.text(digits), size, said))))

# the octet looked at is the one at the place
def looked(
  +tree: Held.Tree,
  left: Nat,
  +at: U32
) -> {Walk.look.in(left, Held.held(tree), at) == Walk.Seen{Held.held(tree), left, at,
  R.seen.at(tree, left, at)}
    : Walk.Seen}:
  match left:
    case 0n:
      {==}
    case 1n+n:
      %Held.peek_same(tree, at) :
        {Walk.seen.of(_, 1n+n, at) == Walk.Seen{Held.held(tree), 1n+n, at, Held.octet(tree, at)} : Walk.Seen}
      {==}

# a signed number, by whether a minus stands first
def signed.at(
  +low: Maybe<&2, N.Int>,
  +high: Maybe<&2, N.Int>,
  +tree: Held.Tree,
  left: Nat,
  +at: U32,
  below: Bool,
  eqn: {U32.is_eq(R.seen.at(tree, left, at), 45) == below : Bool}
) -> Numbered(N.Int, tree, left, at, txt => Quick.signed(low, high, Some{txt}),
  Walk.signed.of(below, low, high, Walk.digits(Walk.minus.on(below,
    Walk.Seen{Held.held(tree), left, at, R.seen.at(tree, left, at)})))):
  match left below:
    case +left False{}:
      signed.plain(low, high, tree, left, at,
        Walk.digits(Walk.Seen{Held.held(tree), left, at, R.seen.at(tree, left, at)}),
        digits_read(tree, left, at, U32.is_eq(R.seen.at(tree, left, at), 48), {==}))
    case 0n True{}:
      Empty.absurd(Numbered(N.Int, tree, 0n, at, txt => Quick.signed(low, high, Some{txt}),
        Walk.signed.of(True{}, low, high, Walk.digits(Walk.minus.on(True{},
          Walk.Seen{Held.held(tree), 0n, at, 0})))), Bools.impossible(eqn))
    case 1n+(+n) True{}:
      +next = U32.add(at, 1)
      +o = Held.octet(tree, at)
      %Equal.sym(Walk.Seen, Walk.look.in(n, Held.held(tree), next),
          Walk.Seen{Held.held(tree), n, next, R.seen.at(tree, n, next)}, looked(tree, n, next)) :
        Numbered(N.Int, tree, 1n+n, at, txt => Quick.signed(low, high, Some{txt}),
          Walk.signed.of(True{}, low, high, Walk.digits(_)))
      signed.minus(low, high, tree, n, at,
        Walk.digits(Walk.Seen{Held.held(tree), n, next, R.seen.at(tree, n, next)}),
        digits_read(tree, n, next, U32.is_eq(R.seen.at(tree, n, next), 48), {==}),
        Equal.sym(U32, o, 45, Text.number_equal(o, 45, eqn)))

# a signed number that stands at a place
def signed(  # noqa: L001 only proofs read it
  +low: Maybe<&2, N.Int>,
  +high: Maybe<&2, N.Int>,
  +tree: Held.Tree,
  +left: Nat,
  +at: U32
) -> Numbered(N.Int, tree, left, at, txt => Quick.signed(low, high, Some{txt}),
    Walk.signed(low, high, Walk.Seen{Held.held(tree), left, at, R.seen.at(tree, left, at)})):
  signed.at(low, high, tree, left, at, U32.is_eq(R.seen.at(tree, left, at), 45), {==})

# --- decimals ---

# whether the walk takes an octet as one of a number's
def num_on(+o: U32) -> Bool:  # noqa: L001 only proofs read it
  Walk.ascii(o, Walk.numeric(o))

# where a number's octets end: the loop comes to the copy of `n` more of them,
# which are a word's characters
def Ran(+tree: Held.Tree, +left: Nat, +at: U32, +count: Nat, -out: Walk.Out<S.Decimal>) -> Type:  # noqa: L001
  &ds: List<&2, U32> -> &n: Nat -> &l: Nat ->
    {out == Walk.decimal.text(Octets.copy(Nat.add(count, n), Held.held(tree), Run.on(n, at)), l, Run.on(n, at))
      : Walk.Out<S.Decimal>} &
    {R.view(tree, left, at) == List.append(&2, U32, ds, R.view(tree, l, Run.on(n, at))) : List<&2, U32>} &
    {Run.chars(tree, n, at) == Utf8.text(ds) : String} &
    W.Wordy(ds)

# the run ends here
def ran.here(
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +count: Nat
) -> Ran(tree, left, at, count, Walk.decimal.text(Octets.copy(count, Held.held(tree), at), left, at)):
  (Nil{}, (0n, (left, (
    %Equal.sym(Nat, Nat.add(count, 0n), count, Run.add_none(count)) :
      {Walk.decimal.text(Octets.copy(count, Held.held(tree), at), left, at) ==
        Walk.decimal.text(Octets.copy(_, Held.held(tree), at), left, at) : Walk.Out<S.Decimal>}
    {==},
    ({==}, ({==}, Unit{}))))))

# one octet of a number before the rest of its run
def ran.more(
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +count: Nat,
  on: {num_on(Held.octet(tree, at)) == True{} : Bool},
  -out: Walk.Out<S.Decimal>,
  rest: Ran(tree, left, U32.add(at, 1), 1n+count, out)
) -> Ran(tree, 1n+left, at, count, out):
  (+ds, p1) = rest
  (+n, p2) = p1
  (+l, p3) = p2
  (came, p4) = p3
  (split, p5) = p4
  (chars, wordy) = p5
  +o = Held.octet(tree, at)
  +e = {on : {num_on(o) == True{} : Bool}}
  +ascii = {Bools.left(U32.is_lt(o, 128), Walk.numeric(o), e) : {U32.is_lt(o, 128) == True{} : Bool}}
  +numeric = {Bools.right(U32.is_lt(o, 128), Walk.numeric(o), e) : {Walk.numeric(o) == True{} : Bool}}
  (o <> ds, (1n+n, (l, (
    %Equal.sym(Nat, Nat.add(count, 1n+n), 1n+Nat.add(count, n), Run.add_more(count, n)) :
      {out == Walk.decimal.text(Octets.copy(_, Held.held(tree), Run.on(n, U32.add(at, 1))), l,
        Run.on(n, U32.add(at, 1))) : Walk.Out<S.Decimal>}
    came,
    (Equal.cong(List<&2, U32>, List<&2, U32>, xs => o <> xs, R.view(tree, left, U32.add(at, 1)),
      List.append(&2, U32, ds, R.view(tree, l, Run.on(n, U32.add(at, 1)))), split),
    (%Equal.sym(String, Utf8.text(o <> ds), SCon{Chr{o}, Utf8.text(ds)},
        Facts.text_ascii(o, ds, Equal.sym(Bool, U32.is_lt(o, 128), True{}, ascii))) :
      {SCon{Chr{o}, Run.chars(tree, n, U32.add(at, 1))} == _ : String}
    Equal.cong(String, String, x => SCon{Chr{o}, x}, Run.chars(tree, n, U32.add(at, 1)), Utf8.text(ds), chars),
    (ascii, (W.wordy(o, c => Walk.numeric(c), numeric, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==},
      {==}, {==}, {==}), wordy))))))))

# a number's octets from a place, by whether the one there is one
def decimal.loop(
  left: Nat,
  +tree: Held.Tree,
  +at: U32,
  +count: Nat,
  on: Bool,
  e: {num_on(Held.octet(tree, at)) == on : Bool}
) -> Ran(tree, left, at, count, Walk.decimal.go(left,
  Walk.Mark{Held.held(tree), Held.octet(tree, at), on}, at, count)):
  match left on:
    case 0n _:
      ran.here(tree, 0n, at, count)
    case 1n+(+n) False{}:
      ran.here(tree, 1n+n, at, count)
    case 1n+(+n) True{}:
      +next = U32.add(at, 1)
      %Held.peek_same(tree, next) :
        Ran(tree, 1n+n, at, count, Walk.decimal.go(n, Walk.mark.num(_), next, 1n+count))
      ran.more(tree, n, at, count, e,
        Walk.decimal.go(n, Walk.mark.num((Held.held(tree), Held.octet(tree, next))), next, 1n+count),
        decimal.loop(n, tree, next, 1n+count, num_on(Held.octet(tree, next)), {==}))

# by whether the copied text is a number's
def decimal.got(  # noqa: S009 a lemma's premises
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +l: Nat,
  +a: U32,
  ds: List<&2, U32>,
  split: {R.view(tree, left, at) == List.append(&2, U32, ds, R.view(tree, l, a)) : List<&2, U32>},
  wordy: W.Wordy(ds),
  ok: Bool,
  e: {V.num.ok(Utf8.text(ds)) == ok : Bool}
) -> Worded(S.Decimal, tree, left, at, l, a, txt => Quick.decimal(Some{txt}),
  Quick.decimal(Some{Utf8.text(ds)})):
  match ds ok:
    case +ds False{}:
      %Equal.sym(Bool, V.num.ok(Utf8.text(ds)), False{}, e) :
        Worded(S.Decimal, tree, left, at, l, a, txt => Quick.decimal(Some{txt}),
          Quick.decimal.of(V.as_num(V.num.go(Utf8.text(ds), _))))
      Unit{}
    case Nil{} True{}:
      Empty.absurd(Worded(S.Decimal, tree, left, at, l, a, txt => Quick.decimal(Some{txt}),
        Quick.decimal(Some{""})), Bools.impossible(e))
    case Con{+o, +r} True{}:
      worded(S.Decimal, tree, left, at, l, a, txt => Quick.decimal(Some{txt}), o, r, split, wordy, e,
        Quick.decimal(Some{Utf8.text(o <> r)}), {==})

# a decimal from the account of its run
def decimal.read(
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  -out: Walk.Out<S.Decimal>,
  run: Ran(tree, left, at, 0n, out)
) -> Numbered(S.Decimal, tree, left, at, txt => Quick.decimal(Some{txt}), out):
  (+ds, p1) = run
  (+n, p2) = p1
  (+l, p3) = p2
  (came, p4) = p3
  (split, p5) = p4
  (chars, wordy) = p5
  +end = Run.on(n, at)
  %Equal.sym(Walk.Out<S.Decimal>, out,
      Walk.decimal.text(Octets.copy(n, Held.held(tree), end), l, end), came) :
    Numbered(S.Decimal, tree, left, at, txt => Quick.decimal(Some{txt}), _)
  %Run.copied(tree, n, at) :
    Numbered(S.Decimal, tree, left, at, txt => Quick.decimal(Some{txt}), Walk.decimal.text(_, l, end))
  %Equal.sym(String, Run.chars(tree, n, at), Utf8.text(ds), chars) :
    Numbered(S.Decimal, tree, left, at, txt => Quick.decimal(Some{txt}),
      Walk.decimal.text((Held.held(tree), _), l, end))
  ({==}, decimal.got(tree, left, at, l, end, ds, split, wordy, V.num.ok(Utf8.text(ds)), {==}))

# a decimal that stands at a place
def decimal(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32
) -> Numbered(S.Decimal, tree, left, at, txt => Quick.decimal(Some{txt}),
    Walk.decimal(Walk.Seen{Held.held(tree), left, at, R.seen.at(tree, left, at)})):
  %Held.peek_same(tree, at) :
    Numbered(S.Decimal, tree, left, at, txt => Quick.decimal(Some{txt}),
      Walk.decimal.go(left, Walk.mark.num(_), at, 0n))
  decimal.read(tree, left, at,
    Walk.decimal.go(left, Walk.mark.num((Held.held(tree), Held.octet(tree, at))), at, 0n),
    decimal.loop(left, tree, at, 0n, num_on(Held.octet(tree, at)), {==}))
