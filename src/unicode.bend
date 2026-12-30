# Whether a body's octets say only characters: they are UTF-8, and no escape in
# them is half a surrogate pair. ezjson reads what isn't as U+FFFD, which would
# hand a handler something the client didn't send.
#
# A backslash starts an escape wherever it stands. Outside a text no JSON has
# one, so such a body is refused either way.
import Base
import ezjson@1.14.0.0/src/octets.bend as Octets

# where a reading of the octets stands
type State is Data:
  # between characters
  Between{}
  # before the last octet, the last two, the last three of a character
  One{}
  Two{}
  Three{}
  # before the second octet after a lead that allows only some
  AfterE0{}
  AfterED{}
  AfterF0{}
  AfterF4{}
  # past a backslash, past `\u`, past `\ud`
  Slash{}
  Code{}
  CodeD{}
  # in the first half of a pair: two digits to go, one, then `\ud` and its half
  High2{}
  High1{}
  Paired{}
  PairedSlash{}
  PairedCode{}
  PairedD{}
  # what no characters have; nothing leads out of it
  Bad{}

# whether an octet is from `low` to `high`
def within(+octet: U32, low: U32, high: U32) -> Bool:
  Bool.not(Bool.or(U32.is_lt(octet, low), U32.is_lt(high, octet)))

# one of two states
def pick(holds: Bool, yes: State, no: State) -> State:
  Bool.pick(State, holds, yes, no)

# whether an octet is a hex digit
def hex(+octet: U32) -> Bool:
  Bool.or(within(octet, 48, 57), Bool.or(within(octet, 97, 102), within(octet, 65, 70)))

# whether an octet is the digit `d`
def digit.d(+octet: U32) -> Bool:
  Bool.or(U32.is_eq(octet, 100), U32.is_eq(octet, 68))

# whether an octet is the second digit of a first half: 8, 9, a, b
def digit.high(+octet: U32) -> Bool:
  Bool.or(within(octet, 56, 57), Bool.or(within(octet, 97, 98), within(octet, 65, 66)))

# whether an octet is the second digit of a second half: c, d, e, f
def digit.low(+octet: U32) -> Bool:
  Bool.or(within(octet, 99, 102), within(octet, 67, 70))

# past the first octet of a character that is longer than one (RFC 3629,
# section 4)
def lead.high(+octet: U32) -> State:
  pick(U32.is_lt(octet, 194), Bad{},
    pick(U32.is_lt(octet, 224), One{},
      pick(U32.is_eq(octet, 224), AfterE0{},
        pick(U32.is_eq(octet, 237), AfterED{},
          pick(U32.is_lt(octet, 240), Two{},
            pick(U32.is_eq(octet, 240), AfterF0{},
              pick(U32.is_lt(octet, 244), Three{},
                pick(U32.is_eq(octet, 244), AfterF4{}, Bad{}))))))))

# past the first octet of a character, by whether it is the only one
def lead.on(ascii: Bool, +octet: U32) -> State:
  match ascii:
    case True{}:
      pick(U32.is_eq(octet, 92), Slash{}, Between{})
    case False{}:
      lead.high(octet)

# past the first octet of a character
def lead(+octet: U32) -> State:
  lead.on(U32.is_lt(octet, 128), octet)

# past one more octet
def step(state: State, +octet: U32) -> State:
  match state:
    case Between{}:
      lead(octet)
    case One{}:
      pick(within(octet, 128, 191), Between{}, Bad{})
    case Two{}:
      pick(within(octet, 128, 191), One{}, Bad{})
    case Three{}:
      pick(within(octet, 128, 191), Two{}, Bad{})
    case AfterE0{}:
      pick(within(octet, 160, 191), One{}, Bad{})
    case AfterED{}:
      pick(within(octet, 128, 159), One{}, Bad{})
    case AfterF0{}:
      pick(within(octet, 144, 191), Two{}, Bad{})
    case AfterF4{}:
      pick(within(octet, 128, 143), Two{}, Bad{})
    case Slash{}:
      pick(U32.is_eq(octet, 117), Code{}, pick(U32.is_lt(octet, 128), Between{}, Bad{}))
    case Code{}:
      pick(digit.d(octet), CodeD{}, pick(hex(octet), Between{}, Bad{}))
    case CodeD{}:
      pick(digit.high(octet), High2{},
        pick(digit.low(octet), Bad{}, pick(hex(octet), Between{}, Bad{})))
    case High2{}:
      pick(hex(octet), High1{}, Bad{})
    case High1{}:
      pick(hex(octet), Paired{}, Bad{})
    case Paired{}:
      pick(U32.is_eq(octet, 92), PairedSlash{}, Bad{})
    case PairedSlash{}:
      pick(U32.is_eq(octet, 117), PairedCode{}, Bad{})
    case PairedCode{}:
      pick(digit.d(octet), PairedD{}, Bad{})
    case PairedD{}:
      pick(digit.low(octet), Between{}, Bad{})
    case Bad{}:
      Bad{}

# past some octets
def run(octets: List<&2, U32>, state: State) -> State:
  match octets:
    case Nil{}:
      state
    case Con{octet, more}:
      run(more, step(state, octet))

# whether a reading may end here
def done(state: State) -> Bool:
  match state:
    case Between{}:
      True{}
    case _:
      False{}

# whether these octets say only characters
def holds(octets: List<&2, U32>) -> Bool:
  done(run(octets, Between{}))

# the same over the octets still in their words, which are given back
def scan.go(left: Nat, got: Array<U32> & U32, +at: U32, state: State) -> Array<U32> & Bool:
  match left got:
    case 0n Tuple{words, _}:
      (words, done(state))
    case 1n+more Tuple{words, octet}:
      scan.go(more, Octets.peek(words, U32.add(at, 1)), U32.add(at, 1), step(state, octet))

# whether a word's four octets are ASCII and none a backslash: no octet has its
# high bit, and adding 127 to what an octet differs from 92 by sets it, unless
# they don't differ
def clean(+word: U32) -> Bool:
  +off = {U32.xor(1549556828, word) : U32}
  Bool.and(U32.is_eq(U32.and(2155905152, word), 0),
    U32.is_eq(U32.and(2155905152, U32.add(2139062143, off)), 2155905152))

# an octet of a word: the first is in its low bits
def octet(word: U32, up: Nat) -> U32:
  U32.and(255, U32.shrn(word, up))

# past a word's four octets, one at a time
def four(state: State, +word: U32) -> State:
  step(step(step(step(state, octet(word, 0n)), octet(word, 8n)), octet(word, 16n)), octet(word, 24n))

# the same between characters, by whether the word is all plain
def four.between(plain: Bool, +word: U32) -> State:
  match plain:
    case True{}:
      Between{}
    case False{}:
      four(Between{}, word)

# past a word's four octets
def quad(state: State, +word: U32) -> State:
  match state:
    case Between{}:
      four.between(clean(word), word)
    case _:
      four(state, word)

# the same as `scan.go`, a word at a time while four octets are left
def scan.words(left: Nat, got: Array<U32> & U32, +at: U32, state: State) -> Array<U32> & Bool:
  match left got:
    case 1n+1n+1n+1n+more Tuple{words, word}:
      +next = {U32.add(at, 4) : U32}
      scan.words(more, Array.get(U32, words, U32.shrn(next, 2n)), next, quad(state, word))
    case rest Tuple{words, _}:
      scan.go(rest, Octets.peek(words, at), at, state)

# whether the first `len` octets say only characters
def scan(len: U32, words: Array<U32>) -> Array<U32> & Bool:
  scan.words(U32.to_nat(len), Array.get(U32, words, 0), 0, Between{})
