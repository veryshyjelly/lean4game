"""Docker Hub access for the private ARM64 BuildKit cache only."""
import json
import os
import subprocess
import sys
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

OWNER = 'veryshyjelly'
NAME = 'lean4game-cache'
REPOS = f'namespaces/{OWNER}/repositories'
REF = f'docker.io/{OWNER}/{NAME}:arm64'


def hub(path, bearer=None, **data):
    headers = {'Content-Type': 'application/json'}
    if bearer:
        headers['Authorization'] = f'Bearer {bearer}'
    payload = json.dumps(data).encode() if data else None
    with urlopen(Request('https://hub.docker.com/v2/' + path, payload, headers), timeout=30) as response:
        return json.load(response)


def check_private(token, publish):
    bearer = hub('auth/token', identifier=OWNER, secret=token)['access_token']
    try:
        repo = hub(f'{REPOS}/{NAME}', bearer)
    except HTTPError as error:
        if error.code != 404 or not publish:
            raise
        # Never rely on auto-creation by a registry push: its default can be public.
        hub(REPOS, bearer, namespace=OWNER, name=NAME, registry='docker.io', is_private=True)
        repo = hub(f'{REPOS}/{NAME}', bearer)
    if (repo['namespace'], repo['name']) != (OWNER, NAME) or repo['is_private'] is not True:
        raise SystemExit('Refusing to use an unverified or public Lean4Game cache')


def main(mode):
    publish = mode == 'publish'
    if publish and (os.environ['GITHUB_REF'] != 'refs/heads/main' or
                    os.environ['GITHUB_EVENT_NAME'] != 'push' or
                    os.environ['GITHUB_REPOSITORY'] != f'{OWNER}/lean4game'):
        raise SystemExit('Only a main push can publish')
    token = os.environ.pop('HUB_TOKEN')
    if not token and not publish:
        print('::warning::Missing read token; building from source')
        return
    if not token:
        raise SystemExit('Missing Docker Hub write token')
    check_private(token, publish)
    subprocess.run(['docker', 'login', 'docker.io', '-u', OWNER, '--password-stdin'],
                   input=token.encode(), check=True)
    if publish:
        cache = os.environ['RUNNER_TEMP'] + '/cache'
        subprocess.run(['skopeo', 'copy', '--preserve-digests', f'oci:{cache}:latest',
                        f'docker://{REF}'], check=True)
    else:
        # Only enable the importer once a private repository has been confirmed.
        with open(os.environ['GITHUB_OUTPUT'], 'a') as outputs:
            print(f'ref={REF}', file=outputs)


if __name__ == '__main__':
    if sys.argv[1:] not in (['read'], ['publish']):
        raise SystemExit('Expected read or publish')
    try:
        main(sys.argv[1])
    except (URLError, subprocess.CalledProcessError) as error:
        if sys.argv[1] != 'read':
            raise
        print(f'::warning::Private cache unavailable ({error}); building from source')
