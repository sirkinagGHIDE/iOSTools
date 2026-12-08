-- BJJ Log: database tables (Supabase project shared with Packing List).
-- Everything here starts with bjj_ and touches nothing else in the project.
-- Run once. Safe to read: it only creates tables and access rules.

-- Who is allowed to use BJJ Log at all. One row: your account.
-- Anyone else who signs up to this Supabase project (e.g. via Packing List)
-- is not in this table, so every rule below refuses them.
create table public.bjj_owner (
  user_id uuid primary key references auth.users(id) on delete cascade
);
alter table public.bjj_owner enable row level security;
create policy bjj_owner_self_read on public.bjj_owner
  for select to authenticated using (user_id = (select auth.uid()));

-- One row per training session.
create table public.bjj_sessions (
  id            uuid primary key default gen_random_uuid(),
  user_id       uuid not null default auth.uid() references auth.users(id) on delete cascade,
  date          date not null default current_date,
  session_type  text not null,
  attire        text not null check (attire in ('gi', 'nogi')),
  total_min     integer not null check (total_min between 1 and 1440),
  sparring_min  integer not null default 0 check (sparring_min >= 0),
  rounds        integer check (rounds >= 0),
  gym           text,
  people        text[] not null default '{}',   -- training partners and instructors
  positions     text[] not null default '{}',
  techniques    text[] not null default '{}',
  notes_worked  text,
  notes_failed  text,
  notes_todo    text,
  source        text not null default 'manual', -- 'manual', 'marune', ...
  external_id   text,                           -- the other app's id, blocks duplicate imports
  raw_import    jsonb,                          -- imported data that fit no field
  deleted_at    timestamptz,                    -- set on delete; cleared by Undo
  created_at    timestamptz not null default now(),
  updated_at    timestamptz not null default now(),
  constraint bjj_sessions_sparring_within_total check (sparring_min <= total_min),
  constraint bjj_sessions_no_duplicate_import unique (user_id, source, external_id)
);
create index bjj_sessions_user_date on public.bjj_sessions (user_id, date desc);

-- Belt and stripe (or black-belt degree) promotions.
create table public.bjj_promotions (
  id          uuid primary key default gen_random_uuid(),
  user_id     uuid not null default auth.uid() references auth.users(id) on delete cascade,
  date        date not null,
  belt        text not null,
  stripes     integer not null default 0 check (stripes between 0 and 6),
  source      text not null default 'manual',
  external_id text,
  created_at  timestamptz not null default now(),
  updated_at  timestamptz not null default now(),
  constraint bjj_promotions_no_duplicate_import unique (user_id, source, external_id)
);

-- Your settings: currently just the editable list of session types.
create table public.bjj_settings (
  user_id       uuid primary key default auth.uid() references auth.users(id) on delete cascade,
  session_types text[] not null default array['Gi','No-Gi','Open Mat','Private','Competition','Drilling','Teaching'],
  updated_at    timestamptz not null default now()
);

-- Keep updated_at current on every change.
create or replace function public.bjj_touch() returns trigger
language plpgsql set search_path = '' as $$
begin new.updated_at := now(); return new; end $$;
create trigger bjj_sessions_touch   before update on public.bjj_sessions   for each row execute function public.bjj_touch();
create trigger bjj_promotions_touch before update on public.bjj_promotions for each row execute function public.bjj_touch();
create trigger bjj_settings_touch   before update on public.bjj_settings   for each row execute function public.bjj_touch();

-- Access rules: only the owner, and only their own rows.
alter table public.bjj_sessions   enable row level security;
alter table public.bjj_promotions enable row level security;
alter table public.bjj_settings   enable row level security;

create policy bjj_sessions_owner on public.bjj_sessions for all to authenticated
  using      (user_id = (select auth.uid()) and exists (select 1 from public.bjj_owner o where o.user_id = (select auth.uid())))
  with check (user_id = (select auth.uid()) and exists (select 1 from public.bjj_owner o where o.user_id = (select auth.uid())));
create policy bjj_promotions_owner on public.bjj_promotions for all to authenticated
  using      (user_id = (select auth.uid()) and exists (select 1 from public.bjj_owner o where o.user_id = (select auth.uid())))
  with check (user_id = (select auth.uid()) and exists (select 1 from public.bjj_owner o where o.user_id = (select auth.uid())));
create policy bjj_settings_owner on public.bjj_settings for all to authenticated
  using      (user_id = (select auth.uid()) and exists (select 1 from public.bjj_owner o where o.user_id = (select auth.uid())))
  with check (user_id = (select auth.uid()) and exists (select 1 from public.bjj_owner o where o.user_id = (select auth.uid())));

-- Signed-out visitors get nothing at all.
revoke all on public.bjj_owner, public.bjj_sessions, public.bjj_promotions, public.bjj_settings from anon;
revoke execute on function public.bjj_touch() from public, anon, authenticated;

-- Then, once, add the owner (run separately; not part of the table setup):
--   insert into public.bjj_owner (user_id) values ('<your auth user id>');
