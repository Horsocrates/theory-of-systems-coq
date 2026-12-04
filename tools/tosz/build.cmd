@echo off
rem build.cmd - builds tosz.exe and qcheck.exe from the extracted code (step C5).
rem
rem   tools\tosz\build.cmd [output folder]
rem
rem OCaml 5.4.1 is called through tos-ocaml.cmd (set TOS_OCAML to use another copy); only
rem ocamlopt, no dune, no libraries beyond the OCaml standard library.  The sources are copied
rem into the output folder and compiled there, so that no build product lands in the repository.
rem Default output folder: C:\Users\abary\tos-audit-build\_opus\c5\bin
setlocal
set "SRC=%~dp0"
set "OUT=%~1"
if "%OUT%"=="" set "OUT=C:\Users\abary\tos-audit-build\_opus\c5\bin"
if "%TOS_OCAML%"=="" set "TOS_OCAML=C:\Users\abary\tos-audit-build\_ocaml\tos-ocaml.cmd"
if not exist "%OUT%" mkdir "%OUT%"
for %%f in (tos_codec.mli tos_codec.ml tosz.ml qcheck.ml) do copy /y "%SRC%%%f" "%OUT%\%%f" >nul
pushd "%OUT%"
rem the extracted module: compiled as it is, its warnings are not shown
call "%TOS_OCAML%" ocamlopt -w -a -c tos_codec.mli tos_codec.ml
if errorlevel 1 goto fail
call "%TOS_OCAML%" ocamlopt -o tosz.exe tos_codec.cmx tosz.ml
if errorlevel 1 goto fail
call "%TOS_OCAML%" ocamlopt -o qcheck.exe tos_codec.cmx qcheck.ml
if errorlevel 1 goto fail
popd
echo built: %OUT%\tosz.exe and %OUT%\qcheck.exe
exit /b 0
:fail
popd
echo build failed
exit /b 1
