# Sends tests/stack.bend, built to JavaScript, large bodies, and says which of
# them it did not live through. Given: the program's path, then if wanted the
# most bytes of a body (the server takes 1 MB) and a part of a case's name.
import json
import os
import socket
import subprocess
import sys
import time

PORT = 18769
# enough for tens of thousands of items, which is past where a function that
# calls itself once an item runs out of stack
SIZE = 200000


def request(path, body):
    """What is answered to a POST of `body`, or to a GET when there is none."""
    with socket.create_connection(("127.0.0.1", PORT), timeout=60) as sock:
        if body is None:
            sock.sendall(b"GET %s HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n" % path.encode())
        else:
            head = (b"POST %s HTTP/1.1\r\nHost: x\r\nContent-Type: application/json\r\n"
                    b"Content-Length: %d\r\nConnection: close\r\n\r\n") % (path.encode(), len(body))
            sock.sendall(head + body)
        got = bytearray()
        while True:
            part = sock.recv(1 << 20)
            if not part:
                return bytes(got)
            got += part


def start(program):
    server = subprocess.Popen(["bun", program], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    for _ in range(200):
        try:
            socket.create_connection(("127.0.0.1", PORT), timeout=1).close()
            return server
        except OSError:
            if server.poll() is not None:
                break
            time.sleep(0.05)
    sys.exit("the server did not start")


def many(part, frame, size=0):
    """As many of `part(i)` as make a body of at most SIZE, in `frame`."""
    parts, length, i = [], len(frame), 0
    while True:
        next_part = part(i)
        length += len(next_part) + 1
        if length > (size or SIZE):
            return (frame % ",".join(parts)).encode()
        parts.append(next_part)
        i += 1


def last(tail, part, frame):
    """The same, with `tail` after them."""
    body = many(part, frame % ("%s," + tail))
    return body


def first(head, part, frame):
    return many(lambda i: head if i == 0 else part(i), frame)


LIST = '{"v":[%s]}'
OBJECT = '{"v":{%s}}'


def nested(opened, inside, closed, n, frame):
    """A value nested N deep, in `frame`."""
    return (frame % (opened * n + inside + closed * n)).encode()


# several times as deep as killed a JavaScript build. These need an ezjson whose
# print does not use the stack a level, past 1.14.0
ARRAYS = ("[", "", "]", 100000)
OBJECTS = ('{"a":', "1", "}", 60000)


def cases():
    """A name, the route, the body and the status of the answer, for each."""
    return [
        ("a list with one item wrong", "/list", first("1", lambda i: '""', LIST), 422),
        ("a list with the last item wrong", "/list", last("1", lambda i: '""', LIST), 422),
        ("a map with the last value wrong", "/map", last('"w":1', lambda i: '"%d":[]' % i, OBJECT), 422),
        ("a list of records with the last wrong", "/pairs",
         last('{"a":1,"b":1}', lambda i: '{"a":"","b":1}', LIST), 422),
        ("a list of wrong items", "/list", many(lambda i: "1", LIST, SIZE // 4), 422),
        ("a map with one value wrong", "/map", first('"w":1', lambda i: '"%d":[]' % i, OBJECT), 422),
        ("a map of wrong values", "/map", many(lambda i: '"%d":1' % i, OBJECT), 422),
        ("a map that names one twice", "/map", many(lambda i: '"a":[]', OBJECT), 422),
        ("a list in a map with one item wrong", "/map", first("1", lambda i: '""', '{"v":{"a":[%s]}}'), 422),
        ("a list of records with one wrong", "/pairs",
         first('{"a":1,"b":1}', lambda i: '{"a":"","b":1}', LIST), 422),
        ("a list of wrong records", "/pairs", many(lambda i: "{}", LIST, SIZE // 4), 422),
        ("a list of what is no record", "/pairs", many(lambda i: "1", LIST, SIZE // 4), 422),
        ("a record with a name twice over", "/pair", many(lambda i: '"a":""', OBJECT), 422),
        ("a record with many other members", "/pair", many(lambda i: '"%d":1' % i, OBJECT), 422),
        ("a strict record with many unknown members", "/strict",
         first('"a":""', lambda i: '"%d":1' % i, OBJECT), 422),
        ("a list of strict records with unknown members", "/stricts",
         many(lambda i: '{"a":"","x":1}', LIST), 422),
        ("a strict record with one unknown name over and over", "/strict",
         first('"a":""', lambda i: '"x":1', OBJECT), 422),
        ("an object of many names", "/object", many(lambda i: '"%d":1' % i, OBJECT), 200),
        ("an object of one name over and over", "/object", many(lambda i: '"a":1', OBJECT), 200),
        ("a body with many other members", "/list", first('"v":[]', lambda i: '"%d":1' % i, "{%s}"), 422),
        ("a body that names one member over and over", "/list", first('"v":[]', lambda i: '"a":1', "{%s}"), 422),
        ("a body that names its field over and over", "/list", many(lambda i: '"v":[]', "{%s}"), 422),
        ("a body of many members, one of them wrong", "/list", first('"v":1', lambda i: '"%d":1' % i, "{%s}"), 422),
        ("a list of texts sent back", "/echo/texts", many(lambda i: '""', LIST), 200),
        ("a map of texts sent back", "/echo/words", many(lambda i: '"%d":""' % i, OBJECT, 5 * SIZE), 200),
        ("a list of records sent back", "/echo/rows", many(lambda i: '{"a":"","b":1}', LIST, 5 * SIZE), 200),
        ("a list of texts and nulls sent back", "/echo/maybes",
         many(lambda i: '""' if i % 2 else "null", LIST), 200),
        ("a map of records and nulls sent back", "/echo/holes",
         many(lambda i: '"%d":%s' % (i, "null" if i % 2 else '{"a":"","b":1}'), OBJECT, 5 * SIZE),
         200),
        ("a list of any values sent back", "/echo/loose", many(lambda i: "[1]", LIST), 200),
        ("a list of one of some names sent back", "/echo/picks", many(lambda i: '"a"', LIST), 200),
        ("an answer of many wrong items", "/bad", many(lambda i: '""', LIST, SIZE // 2), 500),
        ("a record in a record, its list and map long, sent back", "/echo/outer",
         ('{"v":{"in":{"l":[%s],"m":{%s}}}}' % (",".join(['""'] * (SIZE // 2)),
          ",".join('"%d":""' % i for i in range(SIZE // 5)))).encode(), 200),
        ("100,000 records a handler makes", "/made?n=100000", None, 200),
        ("100,000 records a handler writes as JSON", "/written?n=100000", None, 200),
        ("deep arrays, as any value, sent back", "/echo/loose",
         nested(*ARRAYS, LIST), 200),
        ("deep objects, as any value, sent back", "/echo/loose",
         nested(*OBJECTS, LIST), 200),
        ("deep arrays, wrong, told in the error", "/list", nested(*ARRAYS, LIST), 422),
        ("deep objects, wrong, told in the error", "/list", nested(*OBJECTS, LIST), 422),
        ("what is no list", "/list", many(lambda i: '"%d":1' % i, OBJECT), 422),
    ]


def main(program, size=None, only=""):
    global SIZE
    SIZE = int(size) if size else SIZE
    server, failed = start(program), []
    for name, path, body, want in cases():
        if only and only not in name:
            continue
        began = time.time()
        try:
            got = request(path, body)
        except OSError as fault:
            got = str(fault).encode()
        status = got[9:12].decode(errors="replace")
        time.sleep(0.02)
        alive = server.poll() is None
        print("%-52s %s %5.1fs %8d bytes back%s" % (
            name, status, time.time() - began, len(got), "" if alive else "  THE SERVER DIED"), flush=True)
        if not alive or status != str(want):
            failed.append(name)
        if not alive or not status.isdigit():
            server.kill()
            server.wait()
            server = start(program)
    server.kill()
    server.wait()
    if failed:
        sys.exit("failed: " + "; ".join(failed))


main(*sys.argv[1:])
