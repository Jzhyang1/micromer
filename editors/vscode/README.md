# micromer syntax highlighting for VS Code

A TextMate grammar only; there is no code to compile. It highlights the keywords
(`if else while return in ensures effects mut comut`, and the effect words `written read
escapes returned into` inside an `effects (...)` list) and the int types, including bounded ranges
(`uint32_t:0:10:1`) and the ranges of `x in 0:10` and `ensures *n in 2:32:2`. Function names, the `print` builtin, numbers,
operators and comments are highlighted too. It applies to `.mmr` files.

## Install

Recent VS Code only loads extensions recorded in `~/.vscode/extensions/extensions.json`. A folder
or symlink dropped into `~/.vscode/extensions/` by hand is ignored, so package the extension and
install it. Run this from the repo root:

    cd editors/vscode
    nvm exec 22 npx @vscode/vsce@2.32.0 package --allow-missing-repository --skip-license -o micromer-syntax.vsix
    "/Applications/Visual Studio Code.app/Contents/Resources/app/bin/code" --install-extension micromer-syntax.vsix

The version pin and the Node version matter. vsce 3.x needs Node ≥ 22.12, and vsce 2.32 doesn't
run on Node 19. vsce 2.32 on Node 22.11 works.

Then run "Developer: Reload Window". If `code` is on your PATH (Command Palette → "Shell Command:
Install 'code' command in PATH"), use it instead of the full path.

After changing the grammar, bump `version` in `package.json` and repeat both steps. Use
"Developer: Inspect Editor Tokens and Scopes" to see which scope a token gets.
