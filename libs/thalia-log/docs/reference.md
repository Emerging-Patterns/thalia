# thalia-log reference

| | |
| :-- | :-- |
| `requests()` | the plugin, for `T.serve_with` |

A line is `method path status time`, with one blank between them, written to stdout once the reply is there:

```
GET /greet/bend 200 3ms
```

| Field | |
| :-- | :-- |
| method | as it was sent: a `HEAD` is logged as `HEAD` |
| path | as it was sent, not percent-decoded, up to the first `?` |
| status | of the reply that the plugin was handed |
| time | whole milliseconds from before what answers was asked until its reply was there |

**The query string and the headers are not logged**, since they can hold secrets, and neither is a body.

A character of the method or the path that isn't visible ASCII, a blank among them, is written `\xHH` by its number, or `\UHHHHHHHH` from 256 on, and so is a backslash (`\x5C`). No request can end a line, start one of its own or send a terminal an escape sequence.

## Order

A plugin that is listed before this one can answer without asking it, and no line is written then. Listed first, `requests()` logs every request that comes to the plugins, what [thalia-auth](../../thalia-auth/) refuses and [thalia-cors](../../thalia-cors/) answers to a preflight among them.

```bend
T.serve_with([Log.requests(), Auth.bearer(["/health"], is_good)], ...)
```

The status is the one the plugin was handed, so headers or a status that a plugin listed before it changes aren't seen.

## Guarantees and limits

| | Law |
| :-- | :-- |
| A line is one line of printable ASCII with four fields, whatever the request | [LineCannotBeForged](../laws/LineCannotBeForged.bend) |
| The query string, the headers and the body are not in it | [QueryAndHeadersAreNotWritten](../laws/QueryAndHeadersAreNotWritten.bend) |
| What answers is asked once, and its reply handed on as it is after one line | [ReplyIsHandedOn](../laws/ReplyIsHandedOn.bend) |

- The path is logged, so a secret that is part of one, as in `/reset/{token}`, is logged.
- A request that the server refuses itself, because it can't be read or is too large, never comes to a plugin and has no line.
- The time leaves out reading the request and sending the reply.
- Lines go to stdout with ezhttp's `log.out`, which drops one that stdout cannot take now, on a full disk, a pipe whose reader has gone or one that has stopped reading, and says `log: 3 lines dropped` before the next that gets through. The server goes on. A line of more than 4096 octets (512 on macOS) is cut short.
