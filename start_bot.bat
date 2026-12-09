@echo off
cd /d "%~dp0"
title Schedule bot

set PY=python
python --version >nul 2>&1
if errorlevel 1 set PY=py
%PY% --version >nul 2>&1
if errorlevel 1 goto nopython
if not exist ".env" goto noenv

:loop
%PY% bot.py
echo.
echo Bot stopped. Restart in 10 seconds... (close this window to exit)
timeout /t 10 >nul
goto loop

:nopython
echo.
echo PYTHON IS NOT INSTALLED (or only the Microsoft Store stub is present).
echo 1. Download Python from https://www.python.org/downloads/
echo 2. In the installer CHECK the box "Add python.exe to PATH", then Install Now.
echo 3. Close this window and run start_bot.bat again.
pause
exit /b 1

:noenv
echo File .env not found.
echo Copy .env.example to .env and put your BOT_TOKEN in it.
pause
exit /b 1
