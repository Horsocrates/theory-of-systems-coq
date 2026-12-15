@echo off
chcp 65001 >nul
title Кабинет автора — Теория Систем
node "%~dp0serve.mjs" --open
if errorlevel 1 pause
