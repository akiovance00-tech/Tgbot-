Schedule Bot — migration archive
Created: 2026-12-09 18:24:34 +05:00

Included: bot source, Windows launcher, Linux systemd service, migration guide, .env configuration, bot log, SQLite database and dated database backups.
The main data/schedule.db is a consistent SQLite snapshot, made with SQLite's backup API while preserving the source project and bot process. SQLite WAL/SHM sidecar files are intentionally not included; their committed data is in the snapshot.
The project uses only the Python standard library (Python 3.9+); no virtual environment is bundled.

SECURITY: .env contains the Telegram bot token and possibly other private settings. Treat this ZIP as a secret: do not upload or share it publicly. Store it securely and remove it from the Desktop when the transfer is complete.

The original project files and running bot were not modified or stopped.