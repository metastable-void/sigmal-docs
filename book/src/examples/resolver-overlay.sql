-- The binding table is complete for the snapshot. The local byte cache may be partial.
CREATE TABLE binding (
    field TEXT NOT NULL,
    priority INTEGER NOT NULL,
    unit TEXT NOT NULL,
    revision INTEGER NOT NULL,
    PRIMARY KEY (field, priority)
);
CREATE TABLE resident (
    unit TEXT NOT NULL,
    revision INTEGER NOT NULL,
    source BLOB NOT NULL,
    PRIMARY KEY (unit, revision)
);

-- ANCHOR: select
CREATE VIEW api_input AS
SELECT chosen.unit, chosen.revision, resident.source
FROM (
    SELECT unit, revision FROM binding
    WHERE field = 'api' ORDER BY priority LIMIT 1
) AS chosen
LEFT JOIN resident USING (unit, revision);
-- ANCHOR_END: select

CREATE TEMP TABLE checks (
    label TEXT PRIMARY KEY,
    passed INTEGER NOT NULL CHECK (passed = 1)
);
INSERT INTO binding VALUES ('unrelated', 0, 'Patch', 1);
INSERT INTO checks VALUES ('no mapping', NOT EXISTS (SELECT 1 FROM api_input));

INSERT INTO binding VALUES ('api', 1, 'Base', 1);
INSERT INTO resident VALUES ('Base', 1, CAST('&{ number = 7; }' AS BLOB));
INSERT INTO checks
SELECT 'base selected', count(*) = 1 AND count(*) FILTER (
    WHERE unit = 'Base' AND revision = 1 AND source = CAST('&{ number = 7; }' AS BLOB)
) = 1 FROM api_input;

INSERT INTO binding VALUES ('api', 0, 'Patch', 2);
INSERT INTO resident VALUES ('Patch', 1, CAST('&{ number = 9; }' AS BLOB));
INSERT INTO checks
SELECT 'selected revision unavailable locally', count(*) = 1 AND count(*) FILTER (
    WHERE unit = 'Patch' AND revision = 2 AND source IS NULL
) = 1 FROM api_input;

-- The base bytes leave the cache. A mirror supplies the selected revision.
DELETE FROM resident WHERE unit = 'Base' AND revision = 1;
INSERT INTO resident VALUES ('Patch', 2, CAST('&{ other = 11; }' AS BLOB));
INSERT INTO checks
SELECT 'selected revision recovered', count(*) = 1 AND count(*) FILTER (
    WHERE unit = 'Patch' AND revision = 2 AND source = CAST('&{ other = 11; }' AS BLOB)
) = 1 FROM api_input;

-- For the next request the override selects a complete, zero-byte unit.
UPDATE binding SET revision = 3 WHERE field = 'api' AND priority = 0;
INSERT INTO resident VALUES ('Patch', 3, X'');
INSERT INTO checks
SELECT 'present empty source', count(*) = 1 AND count(*) FILTER (
    WHERE unit = 'Patch' AND revision = 3 AND source = X''
) = 1 FROM api_input;

-- A lookup stops after two bytes of the UTF-8 source '"µA"'. The next
-- revision contains '"éB"'. Store the literal sources as raw bytes.
UPDATE binding SET revision = 4 WHERE field = 'api' AND priority = 0;
INSERT INTO resident VALUES ('Patch', 4, X'22C2B54122');
CREATE TEMP TABLE mirror AS SELECT * FROM resident WHERE unit = 'Patch' AND revision = 4;
CREATE TEMP TABLE pending AS
SELECT unit, revision, substr(source, 1, 2) AS prefix FROM api_input;

UPDATE binding SET revision = 5 WHERE field = 'api' AND priority = 0;
INSERT INTO resident VALUES ('Patch', 5, X'22C3A94222');
DELETE FROM resident WHERE unit = 'Patch' AND revision = 4;

-- ANCHOR: resume
CREATE TEMP VIEW resume_parts AS
SELECT pending.prefix, substr(resident.source, length(pending.prefix) + 1) AS suffix
FROM pending JOIN resident USING (unit, revision);
-- ANCHOR_END: resume

INSERT INTO checks VALUES ('pinned suffix unavailable', NOT EXISTS (SELECT 1 FROM resume_parts));
INSERT INTO checks VALUES ('later request sees revision 5',
    (SELECT source FROM api_input) = X'22C3A94222');

-- Following the live selection for the suffix invents a third valid source.
INSERT INTO checks VALUES ('mixed revisions spell a third literal',
    (SELECT hex(pending.prefix) || hex(substr(api_input.source, length(pending.prefix) + 1))
     FROM pending CROSS JOIN api_input) = '22C2A94222');

INSERT INTO resident SELECT * FROM mirror;
INSERT INTO checks VALUES ('resume the pinned source',
    (SELECT hex(prefix) || hex(suffix) FROM resume_parts) = '22C2B54122');

SELECT label FROM checks ORDER BY rowid;
