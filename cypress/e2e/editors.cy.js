import proof from '../fixtures/proof.json'

for (const mask of ['typewriter', 'raw']) {
  it(`${mask} solves TestGame and preserves the proof and rewards`, () => {
    let solution
    cy.intercept('POST', '/api/lean/instances/*/check', req => {
      if (!req.body.tactics.length) req.alias = 'ready'
      if (req.body.tactics.join('\n') === proof.tactics.join('\n')) {
        req.on('response', res => {
          if (res.statusCode === 200) solution = res.body
        })
      }
    })
    cy.visit('/g/test/testgame/helloworld/1', {
      onBeforeLoad(win) {
        win.localStorage.setItem('mask', JSON.stringify(mask))
      },
    })
    cy.wait('@ready', { requestTimeout: 30000 })
    if (mask === 'typewriter') {
      for (const step of proof.tactics) {
        // Lean disables the input until the previous check settles. A request
        // can be superseded, so wait for the editor rather than a specific POST.
        cy.get('textarea:enabled', { timeout: Cypress.config('responseTimeout') })
          .last()
          .should('have.value', '')
          .type(`${step}{enter}`)
      }
    } else {
      cy.get('textarea').type(proof.tactics.join('{enter}{enter}'))
    }
    cy.wrap(null, { timeout: 120000 }).should(() => {
      expect(solution?.completed).to.equal(true)
      const { steps } = solution
      expect(steps.map(step => step.tactic)).to.deep.equal([
        '',
        ...proof.tactics,
      ])
      expect(
        steps.flatMap(step => step.goals.map(goal => goal.type)),
      ).to.deep.equal(proof.goals)
      expect(steps[0].goals[0].hints[0].text).to.equal(proof.hint)
    })
    const checkSave = () =>
      cy.window().should(win => {
        const save = JSON.parse(win.localStorage.getItem('game_progress'))
          .games['g/test/testgame']
        const level = save.data[proof.world][proof.level]
        expect(level.proof).to.deep.equal(proof.tactics)
        expect(level.completed).to.equal(true)
        expect(save.inventory).to.include.members(proof.rewards)
      })
    checkSave()
    cy.reload()
    checkSave()
  })
}
