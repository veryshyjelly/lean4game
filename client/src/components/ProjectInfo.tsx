import { Trans } from 'react-i18next'

import { IssueLink } from '../ErrorPage/ErrorMessage'
import { repository } from '../project'

export function ProjectInfo() {
  return (
    <>
      <p>
        <Trans
          i18nKey="project.maintenance"
          components={{
            githubLink: <a href={repository}>Lean4Game</a>,
            issueLink: <IssueLink />,
          }}
        />
      </p>
      <p>
        <Trans
          i18nKey="project.credits"
          components={{
            upstreamLink: (
              <a href="https://github.com/leanprover-community/lean4game">
                Lean Game Server
              </a>
            ),
            adamLink: <a href="https://hhu-adam.github.io">ADAM</a>,
          }}
        />
      </p>
    </>
  )
}
