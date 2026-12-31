# tests/byroute, run as each of its ways: routes with a need of their own,
# errors of the app's own, the docs pages and a kept document behind the
# plugin, and random targets made of pieces of its paths, for which the route
# that answers is the one the plugin asked about. Given the command that runs
# the app. Not evidence for any guarantee.
import atexit
import collections
import json
import random
import socket
import subprocess
import sys
import tempfile
import time

PORT = 18770
GOOD = 'Authorization: Bearer open-sesame'
USER = 'X-User: ann'
# the routes that are open by their id and that a handler runs for
OPEN = {'list_items', 'show_item', 'deep', 'me', 'opt', 'page'}
command = sys.argv[1:]


def fail(*what):
    print(*what, file=sys.stderr)
    sys.exit(1)


class Server:
    def __init__(self, how, with_):
        self.log = tempfile.NamedTemporaryFile(delete=False)
        self.process = subprocess.Popen(command + [str(PORT), how, with_],
                                        stdout=self.log)
        # a check that fails leaves no server behind
        atexit.register(self.process.kill)
        for _ in range(100):
            try:
                socket.create_connection(('127.0.0.1', PORT), 1).close()
                break
            except OSError:
                time.sleep(0.1)
        if self.process.poll() is not None:
            fail('the server is not up', how, with_)

    def ran(self):
        with open(self.log.name) as log:
            return [line[4:] for line in log.read().split('\n')
                    if line.startswith('ran ')]

    def stop(self):
        self.process.terminate()
        self.process.wait()


Reply = collections.namedtuple('Reply', 'status headers body')


def ask(method, target, *headers):
    sent = '\r\n'.join([f'{method} {target} HTTP/1.1', 'Host: here',
                        'Connection: close', 'Content-Length: 0', *headers])
    got = b''
    with socket.create_connection(('127.0.0.1', PORT), 10) as conn:
        conn.sendall((sent + '\r\n\r\n').encode('utf-8'))
        while True:
            try:
                more = conn.recv(65536)
            except ConnectionResetError:
                break
            if not more:
                break
            got += more
    head, _, body = got.partition(b'\r\n\r\n')
    lines = head.decode('latin-1').split('\r\n')
    if len(lines[0].split()) < 2:
        return Reply(0, {}, b'')
    named = dict((name.lower(), value.strip()) for name, _, value in
                 (line.partition(':') for line in lines[1:]))
    return Reply(int(lines[0].split()[1]), named, body)


def want(status, method, target, *headers, body=None, bearer=None):
    got = ask(method, target, *headers)
    if (got.status != status
            or (body is not None and body.encode() not in got.body)
            or (bearer is not None
                and ('www-authenticate' in got.headers) != bearer)):
        fail(method, target, headers, '->', got, 'wanted', status, body, bearer)
    return got


def secured(text):
    return sorted(f'{method} {path}'
                  for path, item in json.loads(text)['paths'].items()
                  for method, operation in item.items()
                  if 'security' in operation)


def cases(how, with_):
    server = Server(how, with_)
    # the app's shape is for thalia's and the handlers' errors: the plugin's 401
    # stays as it is
    unsigned = '401' if how.startswith('errors') else 'Not signed in'
    # routes with a need: the listed one asks for its own, the other for both
    want(401, 'GET', '/me', body=unsigned, bearer=False)
    want(200, 'GET', '/me', USER, body='"me"')
    want(401, 'GET', '/them', USER, body='Not authenticated', bearer=True)
    want(401, 'GET', '/them', GOOD, body=unsigned, bearer=False)
    want(200, 'GET', '/them', GOOD, USER, body='"them"')
    want(200, 'HEAD', '/me', USER)
    want(401, 'HEAD', '/them', USER)
    # OPTIONS and HEAD
    want(200, 'OPTIONS', '/opt', body='"opt"')
    want(401, 'OPTIONS', '/shut', bearer=True)
    want(200, 'OPTIONS', '/shut', GOOD, body='"shut"')
    want(401, 'OPTIONS', '/items', bearer=True)
    # another method of that path is another route's, /{page}'s when it is there
    if with_ == 'all':
        want(200, 'GET', '/opt', body='"page"')
    else:
        want(401, 'GET', '/opt', bearer=True)
    head = want(200, 'HEAD', '/items')
    if head.body or head.headers['x-asked'] != '=list_items':
        fail('HEAD /items', head)
    # the docs pages: a page where no route answers, else the listed /{page}
    for path in ['/docs', '/swagger']:
        for method in ['GET', 'HEAD']:
            got = want(200, method, path)
            if 'text/html' not in got.headers['content-type']:
                fail(method, path, got)
    if with_ != 'all':
        want(401, 'GET', '/docs/', bearer=True)
        want(401, 'GET', '/d%6Fcs', bearer=True)
        want(401, 'POST', '/docs', bearer=True)
    # the document
    if with_ == 'closed':
        want(401, 'GET', '/openapi.json', bearer=True)
        want(401, 'HEAD', '/openapi.json')
    else:
        want(200, 'GET', '/openapi.json')
        want(200, 'HEAD', '/openapi.json')
    document = want(200, 'GET', '/openapi.json', GOOD).body
    closed = ['delete /items/{id}', 'get /admin', 'get /items/export',
              'get /one', 'get /them', 'get /two', 'options /shut',
              'post /items']
    if secured(document) != closed:
        fail(how, with_, 'secured', secured(document))
    server.stop()
    return document


PIECES = ['/'] * 14 + [
    'items', 'export', 'admin', 'deep', 'one', 'two', 'me', 'them', 'opt',
    'shut', 'docs', 'swagger', 'openapi.json', '7', '{id}', '{page}', '.', '..',
    '%', '%2F', '%2f', '%25', '%3F', '%23', '%00', '%20', '%2E', '%4', '%zz',
    '?', '#', '=', '&', ';', '+', ':', '*', '@', 'http://here', 'é', 'I', 'A']
PATHS = ['/items', '/items/export', '/items/7', '/admin', '/deep', '/one',
         '/two', '/me', '/them', '/opt', '/shut', '/docs', '/swagger',
         '/openapi.json']
METHODS = ['GET'] * 8 + ['HEAD', 'POST', 'PUT', 'DELETE', 'OPTIONS', 'PATCH',
                         'get']


def written(text):
    # some of its characters as %XX, in either case
    return ''.join(
        f'%{ord(c):02{random.choice("xX")}}' if c != '/'
        and random.random() < 0.15 else c for c in text)


def target():
    if random.random() < 0.5:
        text = written(random.choice(PATHS))
        for _ in range(random.choice([0, 0, 1, 1, 2])):
            at = random.randrange(len(text) + 1)
            text = text[:at] + random.choice(PIECES) + text[at:]
    else:
        text = '/' + ''.join(written(random.choice(PIECES))
                             for _ in range(random.randrange(1, 8)))
    return text


def fuzz(with_, count):
    random.seed(with_)
    requests = [(random.choice(METHODS), target()) for _ in range(count)]
    server = Server('plain', with_)
    without = [ask(method, path, USER) for method, path in requests]
    ran = server.ran()
    if not set(ran) <= OPEN:
        fail('without a token these ran:', set(ran) - OPEN)
    shut = [ask(method, path, USER, GOOD) for method, path in requests]
    server.stop()
    let_through, answered = 0, collections.Counter()
    for (method, path), free, full in zip(requests, without, shut):
        mark = full.headers.get('x-asked')
        name = None
        if full.status == 200 and full.body.startswith(b'"'):
            name = json.loads(full.body)
        # the route that answered is the one that was asked about
        if name is not None:
            twin = name in ('one', 'two')
            if mark != ('=' if twin else '=' + name):
                fail(method, path, 'asked', mark, 'answered', name)
            answered[name] += 1
        if full.status == 204 and mark != '=drop_item':
            fail(method, path, 'asked', mark, 'answered drop_item')
        if mark == '-' and name is not None:
            fail(method, path, 'no route, yet', name)
        if free.status not in (0, 401) and 'x-asked' in free.headers:
            let_through += 1
            if (free.status, free.headers['x-asked'], free.body) != (
                    full.status, mark, full.body):
                fail(method, path, 'without', free, 'with', full)
            page = path.split('?')[0] in ('/docs', '/swagger', '/openapi.json')
            if not (mark[1:] in OPEN if mark != '-' else page):
                fail(method, path, 'open, yet', mark, free)
    # a docs page is its plugin's, though /{page} takes its path (the reference
    # says so): no handler runs for it
    by_handler = sum(1 for free in without
                     if free.status == 200 and free.headers.get('x-asked', '-')
                     != '-' and 'text/html' not in free.headers['content-type'])
    if len(ran) != by_handler:
        fail('handlers ran', len(ran), 'times for', by_handler, 'replies')
    statuses = collections.Counter(reply.status for reply in without)
    print(f'{with_}: {count} targets, {let_through} let through,',
          f'statuses without a token {dict(sorted(statuses.items()))},',
          f'routes that answered with one {dict(sorted(answered.items()))}')


for with_ in ['all', 'pages', 'closed']:
    made = {how: cases(how, with_)
            for how in ['plain', 'kept', 'errors', 'errors-kept']}
    if made['plain'] != made['kept'] or made['errors'] != made['errors-kept']:
        fail(with_, 'a kept document is another one')
for with_ in ['all', 'pages']:
    fuzz(with_, 2000)
