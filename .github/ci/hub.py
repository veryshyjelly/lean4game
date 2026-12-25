"""Manage the public player repository only. Never change a repository's visibility."""
import json
import os
import re
from pathlib import Path
import sys
from urllib.error import HTTPError
from urllib.request import Request, urlopen

OWNER = 'veryshyjelly'
NAME = 'lean4game'
REPOS = f'namespaces/{OWNER}/repositories'


def hub(path, token=None, method='GET', **body):
    headers = {'Content-Type': 'application/json'}
    if token:
        headers['Authorization'] = f'Bearer {token}'
    data = json.dumps(body).encode() if body else None
    request = Request('https://hub.docker.com/v2/' + path, data, headers, method=method)
    with urlopen(request, timeout=30) as response:
        return json.load(response) if method != 'PATCH' else None


def ensure_public(token):
    try:
        repo = hub(f'{REPOS}/{NAME}', token)
    except HTTPError as error:
        if error.code != 404:
            raise
        hub(REPOS, token, 'POST', namespace=OWNER, name=NAME, registry='docker.io', is_private=False)
        repo = hub(f'{REPOS}/{NAME}', token)
    if (repo['namespace'], repo['name']) != (OWNER, NAME) or repo['is_private'] is not False:
        raise SystemExit('Expected a public veryshyjelly/lean4game repository; refusing to publish')


def quick_start():
    text, separator, _ = Path('README.md').read_text().partition('## Hosting with Docker')
    if not separator or 'docker cp lean4game:' not in text or len(text) > 25000:
        raise SystemExit('Expected a self-contained Docker Hub quick start')
    # Docker Hub needs ordinary Markdown instead of GitHub’s native video player.
    text = re.sub(r'^https://github\.com/user-attachments/assets/[a-f0-9-]+$',
                  '[![Play the Lean4Game intro](doc/media/intro.webp)](doc/media/intro.mp4)',
                  text, count=1, flags=re.MULTILINE)
    # Relative media links work on GitHub, but not in the Docker Hub overview.
    root = f'https://github.com/{OWNER}/{NAME}'
    return (text.replace('(doc/media/README.md)', f'({root}/blob/main/doc/media/README.md)')
                .replace('(doc/media/', f'({root}/raw/main/doc/media/')
                .replace('](cli/README.md', f']({root}/blob/main/cli/README.md')
                .replace('](zed/README.md', f']({root}/blob/main/zed/README.md')
                .replace('](doc/server/setup.md', f']({root}/blob/main/doc/server/setup.md')
                .replace('](#creating-a-game)', f']({root}#creating-a-game)'))


if __name__ == '__main__':
    if sys.argv[1:] not in (['prepare'], ['readme']):
        raise SystemExit('Expected prepare or readme')
    token = hub('auth/token', method='POST', identifier=OWNER, secret=os.environ['HUB_TOKEN'])['access_token']
    ensure_public(token)
    if sys.argv[1] == 'readme':
        # A registry push token may not have permission to edit Hub metadata.
        # Only the overview is optional; authentication and visibility checks above are not.
        try:
            hub(f'{REPOS}/{NAME}', token, 'PATCH', full_description=quick_start())
        except HTTPError as error:
            if error.code != 403:
                raise
            print('::warning::Docker Hub denied the README update (HTTP 403); '
                  'the verified image is published, but the overview was not updated.')
