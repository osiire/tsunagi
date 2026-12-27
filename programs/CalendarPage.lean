module
public import Tsunagi
/-! What the browser gets from `Calendar.lean`: one page, its style and its script. The script shows all that people wrote only as text, never as HTML, and the page allows no script but this one. Japanese or English, as the browser is set. -/

@[expose] public section
namespace calendar

def page : String := r###"<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>Calendar</title>
<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 32 32'%3E%3Crect x='3' y='5' width='26' height='24' rx='6' fill='%23176b5b'/%3E%3Crect x='3' y='11' width='26' height='2' fill='%23fff'/%3E%3Ccircle cx='21' cy='21' r='4' fill='%23ffb84d'/%3E%3C/svg%3E">
<link rel="stylesheet" href="/style.css"><script src="/app.js" defer></script></head><body><noscript>This page needs JavaScript.</noscript></body></html>
"###

def style : String := r###":root{color-scheme:light dark;--bg:#f6f5f1;--card:#fff;--ink:#23302d;--soft:#6c7a76;--line:#dfe2dc;--main:#176b5b;--onmain:#fff;--today:#e4f1ed;--weekend:#fafaf6;--bad:#b3362b;
--c0:#176b5b;--c1:#2864b4;--c2:#b4472a;--c3:#8a5a00;--c4:#8542a0;--c5:#b02a62;--c6:#4c6b1f;--c7:#5b6470}
@media(prefers-color-scheme:dark){:root{--bg:#141a19;--card:#1c2422;--ink:#e3eae7;--soft:#95a39f;--line:#313c39;--main:#62c4ae;--onmain:#0d211c;--today:#1f3a34;--weekend:#19201f;--bad:#ff8d80;
--c0:#62c4ae;--c1:#82b1f5;--c2:#f59a7c;--c3:#e6b34f;--c4:#cf9be6;--c5:#f58fb6;--c6:#a9cc73;--c7:#aab4c0}}
*{box-sizing:border-box}html,body{height:100%}body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.5 system-ui,"Hiragino Sans","Noto Sans JP",sans-serif}
button,input,select,textarea{font:inherit;color:inherit}button{cursor:pointer;background:var(--card);border:1px solid var(--line);border-radius:8px;padding:6px 12px;white-space:nowrap}button:hover{border-color:var(--soft)}
button.main{background:var(--main);border-color:var(--main);color:var(--onmain);font-weight:600}button.bare{background:none;border-color:transparent}button.danger{color:var(--bad)}button:disabled{opacity:.5}
:focus-visible{outline:2px solid var(--main);outline-offset:1px}
input,select,textarea{background:var(--card);border:1px solid var(--line);border-radius:8px;padding:7px 10px;width:100%;min-width:0}textarea{resize:vertical}[hidden]{display:none!important}
.app{height:100dvh;display:flex;flex-direction:column}
header{display:flex;align-items:center;gap:8px 14px;padding:10px 18px;flex-wrap:wrap}header h1{font-size:19px;margin:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;max-width:40vw;cursor:text}
.live{font-size:12px;color:var(--soft);display:flex;align-items:center;gap:6px;white-space:nowrap}.live::before{content:"";width:8px;height:8px;border-radius:50%;background:var(--bad)}.live.on::before{background:#2fa36b}
.people{display:flex;margin-left:auto}.people span{width:30px;height:30px;border-radius:50%;display:grid;place-items:center;font-size:13px;font-weight:600;color:var(--card);background:var(--c);border:2px solid var(--bg);margin-left:-7px}
nav{display:flex;align-items:center;gap:8px;padding:0 18px 10px;flex-wrap:wrap}nav h2{font-size:17px;margin:0 8px;font-weight:600;font-variant-numeric:tabular-nums}nav .gap{flex:1}
.views{display:flex}.views button{border-radius:0}.views button:first-child{border-radius:8px 0 0 8px}.views button:last-child{border-radius:0 8px 8px 0;border-left:0}.views button[aria-pressed=true]{background:var(--today);font-weight:600}
main{flex:1;min-height:0;margin:0 18px 18px;background:var(--card);border:1px solid var(--line);border-radius:12px;overflow:hidden;display:flex;flex-direction:column}
.k0{--c:var(--c0)}.k1{--c:var(--c1)}.k2{--c:var(--c2)}.k3{--c:var(--c3)}.k4{--c:var(--c4)}.k5{--c:var(--c5)}.k6{--c:var(--c6)}.k7{--c:var(--c7)}
.names{display:grid;grid-template-columns:repeat(7,1fr);border-bottom:1px solid var(--line);font-size:12px;color:var(--soft);text-align:center}.names div{padding:5px}
.weeks{flex:1;min-height:0;display:grid;grid-auto-rows:1fr}.week{position:relative;display:grid;grid-template-columns:repeat(7,1fr);min-height:0;overflow:hidden}.week+.week{border-top:1px solid var(--line)}
.day{border-left:1px solid var(--line);padding:3px 5px;min-width:0;cursor:pointer}.day:first-child{border-left:0}.day.weekend{background:var(--weekend)}.day.other .num{opacity:.4}.day.over,.col.over{background:var(--today)}
.num{border:0;background:none;padding:0;font-size:12.5px;min-width:22px;height:22px;border-radius:11px;display:inline-grid;place-items:center;font-variant-numeric:tabular-nums}.today .num{background:var(--main);color:var(--onmain);font-weight:700}
.ev{position:absolute;border:0;border-radius:5px;padding:0 6px;text-align:left;font-size:12.5px;line-height:20px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;background:color-mix(in srgb,var(--c) 17%,var(--card));color:color-mix(in srgb,var(--c) 75%,var(--ink));font-weight:500}
.ev:hover{background:color-mix(in srgb,var(--c) 28%,var(--card))}.week .ev{height:20px}.dragging .ev{pointer-events:none}.ev.dot{background:none}.ev.dot::before{content:"";display:inline-block;width:7px;height:7px;border-radius:50%;background:var(--c);margin-right:5px;vertical-align:1px}.ev.dot:hover{background:var(--today)}
.ev b{font-weight:400;opacity:.75;margin-right:4px;font-variant-numeric:tabular-nums}.more{position:absolute;border:0;background:none;padding:0 6px;font-size:12px;line-height:20px;color:var(--soft);text-align:left}
.ev.new{animation:new 2.4s ease-out}@keyframes new{0%,45%{box-shadow:0 0 0 3px var(--c)}100%{box-shadow:0 0 0 3px transparent}}@media(prefers-reduced-motion:reduce){.ev.new{animation-duration:.01s}}
.heads{display:grid;padding-left:52px;border-bottom:1px solid var(--line);flex:none}.heads .names{grid-template-columns:repeat(var(--n),1fr);border:0}.heads .names div{border-left:1px solid var(--line)}.heads .names .num{font-size:15px;min-width:26px;height:26px;border-radius:13px;margin-left:4px;color:var(--ink)}.heads .names .today .num{color:var(--onmain)}
.heads .week{border-top:1px solid var(--line);grid-template-columns:repeat(var(--n),1fr)}
.scroll{overflow-y:auto;flex:1;min-height:0}.hours{position:relative;display:grid;grid-template-columns:52px repeat(var(--n),1fr);height:1152px}.hours .at{position:absolute;left:0;width:46px;text-align:right;font-size:11px;color:var(--soft);transform:translateY(-50%);font-variant-numeric:tabular-nums}
.col{position:relative;border-left:1px solid var(--line);background-image:linear-gradient(var(--line) 1px,transparent 1px);background-size:100% 48px;cursor:pointer}.col .ev{display:flex;flex-direction:column;justify-content:flex-start;white-space:normal;line-height:1.3;padding:3px 6px;border-left:3px solid var(--c);border-radius:4px;box-shadow:0 0 0 1px var(--card)}.now{position:absolute;left:0;right:0;border-top:2px solid var(--bad);pointer-events:none;z-index:2}
dialog{border:1px solid var(--line);border-radius:14px;background:var(--card);color:var(--ink);padding:20px;width:min(460px,calc(100vw - 24px));max-height:calc(100dvh - 24px);overflow:auto;box-shadow:0 20px 60px #0004}dialog::backdrop{background:#0006}dialog h2{margin:0 0 14px;font-size:18px}
form{display:grid;gap:12px}label{display:grid;gap:3px;font-size:12.5px;color:var(--soft)}label>*{font-size:15px;color:var(--ink)}label.check{display:flex;align-items:center;gap:8px;font-size:14px;color:var(--ink)}label.check input{width:auto}.two{display:grid;grid-template-columns:1fr 1fr;gap:10px}.pair{display:flex;gap:6px}.pair input[type=time]{width:auto;flex:none}
.colors{display:flex;gap:9px;border:0;padding:0;margin:0}.colors input{appearance:none;width:26px;height:26px;padding:0;border-radius:50%;background:var(--c);border:3px solid var(--card);box-shadow:0 0 0 1px var(--line);cursor:pointer}.colors input:checked{box-shadow:0 0 0 2px var(--c)}
.foot{display:flex;gap:8px;align-items:center}.foot .gap{flex:1}.by{font-size:12.5px;color:var(--soft);margin:0}.warn{border-left:4px solid var(--c3);background:var(--bg);padding:9px 12px;border-radius:0 8px 8px 0;font-size:14px;display:grid;gap:6px;white-space:pre-wrap;overflow-wrap:anywhere}.warn.no{border-color:var(--bad)}
.toasts{position:fixed;right:18px;bottom:18px;display:grid;gap:8px;justify-items:end;z-index:9;width:max-content;max-width:calc(100vw - 24px)}.toast{background:var(--ink);color:var(--bg);border-radius:10px;padding:8px 14px;font-size:14px;display:flex;gap:12px;align-items:center;overflow-wrap:anywhere}.toast button{background:none;border:0;color:inherit;text-decoration:underline;padding:0}
.home{max-width:520px;margin:0 auto;padding:12vh 20px 40px;display:grid;gap:22px}.home h1{font-size:30px;line-height:1.25;margin:0;text-wrap:balance}.home p{margin:0;color:var(--soft)}.home form{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:16px}.home ul{list-style:none;margin:0;padding:0;display:grid;gap:8px}.home li a{display:block;background:var(--card);border:1px solid var(--line);border-radius:10px;padding:10px 14px;color:inherit;text-decoration:none;font-weight:500}.home li a:hover{border-color:var(--main)}.home h2{font-size:14px;margin:0 0 8px;color:var(--soft)}
@media(max-width:640px){.add span{display:none}header{padding:8px 10px}nav{padding:0 10px 8px;gap:5px}nav button{padding:6px 9px}nav h2{order:-1;width:100%;margin:0 2px;font-size:16px}main{margin:0;border-radius:0;border-width:1px 0 0}.week .ev,.more{padding:0 2px;font-size:11px}.week .ev b{display:none}.day{padding:2px}.heads{padding-left:38px}.hours{grid-template-columns:38px repeat(var(--n),1fr)}.hours .at{width:34px}}
"###

def script : String := r###""use strict";
const words = {
  en: {calendars: "Shared calendars", lead: "Make a calendar and send its address to the others. What one of you writes, all see at once.", joining: "Has somebody shared a calendar with you? Then open the address that they sent. A new one is another calendar, even with the same name.", name: "Name of the calendar", make: "Make a calendar", recent: "Here you were before", today: "Today", month: "Month", week: "Week", share: "Share", add: "New event", live: "Live", cut: "Connecting…", before: "Earlier", after: "Later",
    title: "Title", start: "Start", stop: "End", whole: "All day", repeats: "Repeats", never: "Does not repeat", daily: "Every day", weekly: "Every week", monthly: "Every month", yearly: "Every year", till: "Until (may be empty)", note: "Note", color: "Color", save: "Save", cancel: "Cancel", remove: "Delete", edit: "Change event", more: n => `${n} more`,
    you: "Your name", youWhy: "The others see who is here, and who wrote something.", go: "Go on", by: a => `Last change by ${a}`, somebody: "Somebody", series: "This changes all of the series.",
    put: (a, t) => `${a} added “${t}”`, changed: (a, t) => `${a} changed “${t}”`, removed: (a, t) => `${a} deleted “${t}”`, renamed: (a, t) => `${a} renamed the calendar to “${t}”`, undo: "Undo", gone: "Deleted",
    conflict: (a, t) => `${a} has changed this in the meantime. Now it says:\n${t}`, conflictGone: "Somebody has deleted this in the meantime. You can save it as a new event.", mine: "Save mine", theirs: "Take that one", failed: "This could not be saved. Your text is still here, so try again.", order: "The end is before the start.", tillOrder: "The last day is before the start.",
    shareWhy: "Whoever has this address can read and change the calendar. Send it only to those who should.", copy: "Copy", copied: "Copied", feed: "To subscribe in another calendar (iCal, only to read)", close: "Close", lost: "This calendar is not there.", home: "All calendars", rename: "Rename the calendar"},
  ja: {calendars: "共有カレンダー", lead: "カレンダーを作って、アドレスを相手に送ってください。誰かが書き込むと、すぐ全員の画面に出ます。", joining: "共有してもらったカレンダーは、送られたアドレスを開いてください。ここで作ると、同じ名前でも別のカレンダーになります。", name: "カレンダーの名前", make: "カレンダーを作る", recent: "前に開いたカレンダー", today: "今日", month: "月", week: "週", share: "共有", add: "予定を追加", live: "同期中", cut: "接続しています…", before: "前へ", after: "次へ",
    title: "タイトル", start: "開始", stop: "終了", whole: "終日", repeats: "繰り返し", never: "繰り返さない", daily: "毎日", weekly: "毎週", monthly: "毎月", yearly: "毎年", till: "最後の日（空でもよい）", note: "メモ", color: "色", save: "保存", cancel: "やめる", remove: "削除", edit: "予定の変更", more: n => `ほか${n}件`,
    you: "あなたの名前", youWhy: "今見ている人と、書き込んだ人として、ほかの人に表示されます。", go: "はじめる", by: a => `最後の変更: ${a}`, somebody: "誰か", series: "繰り返しの全部が変わります。",
    put: (a, t) => `${a}さんが「${t}」を追加しました`, changed: (a, t) => `${a}さんが「${t}」を変更しました`, removed: (a, t) => `${a}さんが「${t}」を削除しました`, renamed: (a, t) => `${a}さんがカレンダーの名前を「${t}」に変えました`, undo: "元に戻す", gone: "削除しました",
    conflict: (a, t) => `編集している間に、${a}さんが変更しました。今の内容:\n${t}`, conflictGone: "編集している間に、誰かが削除しました。新しい予定として保存できます。", mine: "自分の内容で保存", theirs: "相手の内容にする", failed: "保存できませんでした。入力は残っているので、もう一度試してください。", order: "終了が開始より前です。", tillOrder: "最後の日が開始より前です。",
    shareWhy: "このアドレスを知っている人は、誰でも見たり書いたりできます。見せてよい人にだけ送ってください。", copy: "コピー", copied: "コピーしました", feed: "ほかのカレンダーアプリに登録する（iCal、表示のみ）", close: "閉じる", lost: "このカレンダーはありません。", home: "カレンダーの一覧", rename: "カレンダーの名前を変える"}};
const lang = navigator.language.startsWith("ja") ? "ja" : "en", T = words[lang], locale = navigator.language;
document.documentElement.lang = lang;

/** An element. What is in it becomes text. */
function h(tag, props = {}, ...inside) {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(props)) {
    if (k.startsWith("on")) e.addEventListener(k.slice(2), v);
    else if (k === "class") e.className = v;
    else if (k.startsWith("aria-")) e.setAttribute(k, v);
    else if (v !== undefined) e[k] = v;
  }
  e.append(...inside.flat().filter(x => x !== null && x !== undefined && x !== false)); return e;
}
const store = {get(k, or) { try { return JSON.parse(localStorage.getItem(k)) ?? or; } catch { return or; } }, set(k, v) { try { localStorage.setItem(k, JSON.stringify(v)); } catch {} }};

// Days are counted from 1970, without any time zone. An event has a day and perhaps a time, as on a clock on the wall.
const two = n => String(n).padStart(2, "0"), num = s => Date.UTC(+s.slice(0, 4), +s.slice(5, 7) - 1, +s.slice(8, 10)) / 864e5;
const at = n => new Date(n * 864e5), str = n => at(n).toISOString().slice(0, 10), weekday = n => at(n).getUTCDay();
const todayNum = () => { const d = new Date(); return Date.UTC(d.getFullYear(), d.getMonth(), d.getDate()) / 864e5; };
const minutes = s => s.length > 10 ? +s.slice(11, 13) * 60 + +s.slice(14, 16) : 0, clockText = m => `${two(Math.floor(m / 60))}:${two(m % 60)}`;
const show = (n, options) => new Intl.DateTimeFormat(locale, {...options, timeZone: "UTC"}).format(at(n));
const firstDay = (() => { try { const l = new Intl.Locale(locale); return ((l.getWeekInfo?.() ?? l.weekInfo).firstDay) % 7; } catch { return 0; } })();
const weekOf = n => n - (weekday(n) - firstDay + 7) % 7;
const isWhole = e => e.start.length === 10;
/** The last day on which it is seen. What ends at midnight is not on the next day. */
const lastDay = e => { const a = num(e.start), b = num(e.stop); return !isWhole(e) && b > a && minutes(e.stop) === 0 ? b - 1 : b; };
/** The days between `from` and `to` on which it begins, also if it began before and still goes on. */
function begins(e, from, to) {
  const first = num(e.start), long = lastDay(e) - first, last = Math.min(to, e.till ? num(e.till) : Infinity), out = [];
  const add = n => { if (n >= first && n <= last && n + long >= from) out.push(n); };
  if (!e.repeats) { if (first <= to && first + long >= from) out.push(first); }
  else if (e.repeats === "daily" || e.repeats === "weekly") {
    const step = e.repeats === "daily" ? 1 : 7;
    for (let n = first + Math.max(0, Math.ceil((from - long - first) / step)) * step; n <= last; n += step) add(n);
  } else {
    const d = at(first), a = at(Math.max(first, from - long)), day = d.getUTCDate();
    for (let y = a.getUTCFullYear(), m = e.repeats === "yearly" ? d.getUTCMonth() : a.getUTCMonth(); ;) {
      const t = new Date(Date.UTC(y, m, 1)), n = t / 864e5; if (n > last) break;
      // A month without this day has no such event, as in iCalendar.
      const x = new Date(Date.UTC(y, m, day)); if (x.getUTCMonth() === t.getUTCMonth()) add(x / 864e5);
      if (e.repeats === "yearly") y++; else m++;
    }
  }
  return out;
}

if (location.pathname === "/") home(); else calendar(location.pathname.split("/")[2]);

function home() {
  document.title = T.calendars;
  const name = h("input", {maxLength: 100, required: true, autofocus: true}), problem = h("p", {class: "warn no", hidden: true}, T.failed);
  const recent = store.get("recent", []);
  const make = async ev => {
    ev.preventDefault(); problem.hidden = true;
    try {
      const a = await fetch("/new", {method: "POST", body: new URLSearchParams({name: name.value})}); if (!a.ok) throw 0;
      location.href = `/c/${(await a.json()).key}`;
    } catch { problem.hidden = false; }
  };
  document.body.append(h("div", {class: "home"}, h("h1", {}, T.calendars), h("p", {}, T.lead), h("p", {}, T.joining), h("form", {onsubmit: make}, h("label", {}, T.name, name), problem, h("button", {class: "main"}, T.make)),
    recent.length > 0 && h("section", {}, h("h2", {}, T.recent), h("ul", {}, recent.map(r => h("li", {}, h("a", {href: `/c/${r.key}`}, r.name)))))));
}

function calendar(key) {
  const events = new Map(), mine = new Set(), busy = new Map(), fresh = new Map();
  let name = "", me = store.get("me", ""), view = store.get("view", "month"), day = todayNum(), source = null, form = null, scrolled = false;
  const byName = s => [...s].reduce((n, c) => (n * 31 + c.codePointAt(0)) % 8, 7);

  // The frame
  const title = h("h1", {title: T.rename, tabIndex: 0, onclick: () => rename(), onkeydown: e => { if (e.key === "Enter") rename(); }}), live = h("span", {class: "live", role: "status"}, T.cut), people = h("div", {class: "people"});
  const range = h("h2"), main = h("main"), toasts = h("div", {class: "toasts", role: "status"});
  const views = {month: h("button", {onclick: () => look("month")}, T.month), week: h("button", {onclick: () => look("week")}, T.week)};
  document.body.append(h("div", {class: "app"},
    h("header", {}, title, live, people, h("button", {onclick: share}, T.share), h("button", {class: "main add", "aria-label": T.add, onclick: () => edit(null, {start: str(day)})}, "＋", h("span", {}, " ", T.add))),
    h("nav", {}, h("button", {onclick: () => { day = todayNum(); scrolled = false; draw(); }}, T.today), h("button", {"aria-label": T.before, onclick: () => step(-1)}, "‹"), h("button", {"aria-label": T.after, onclick: () => step(1)}, "›"), range, h("span", {class: "gap"}), h("div", {class: "views"}, views.month, views.week)), main), toasts);
  function look(v) { view = v; scrolled = false; store.set("view", v); draw(); }
  const narrow = () => innerWidth < 640;
  function step(n) {
    if (view === "week") day += n * (narrow() ? 3 : 7);
    else { const d = at(day); day = Date.UTC(d.getUTCFullYear(), d.getUTCMonth() + n, 1) / 864e5; }
    draw();
  }
  document.addEventListener("keydown", e => {
    if (e.ctrlKey || e.metaKey || e.altKey || document.querySelector("dialog[open]") || /^(INPUT|TEXTAREA|SELECT)$/.test(e.target.tagName)) return;
    const act = {t: () => { day = todayNum(); draw(); }, n: () => edit(null, {start: str(day)}), m: () => look("month"), w: () => look("week"), ArrowLeft: () => step(-1), ArrowRight: () => step(1)}[e.key];
    if (act) { e.preventDefault(); act(); }
  });
  addEventListener("resize", () => draw()); setInterval(() => draw(), 60000);

  function toast(text, label, act) {
    const t = h("div", {class: "toast"}, text, label && h("button", {onclick: () => { t.remove(); act(); }}, label));
    toasts.append(t); while (toasts.children.length > 3) toasts.firstChild.remove(); setTimeout(() => t.remove(), label ? 9000 : 5000);
  }

  // What the server tells
  function remember() {
    title.textContent = name; document.title = name;
    store.set("recent", [{key, name}, ...store.get("recent", []).filter(r => r.key !== key)].slice(0, 20));
  }
  const who = a => a || T.somebody;
  function listen() {
    source?.close(); source = new EventSource(`/c/${key}/events?name=${encodeURIComponent(me)}`);
    const on = (type, f) => source.addEventListener(type, e => f(JSON.parse(e.data)));
    source.onopen = () => { live.textContent = T.live; live.classList.add("on"); };
    source.onerror = async () => {
      live.textContent = T.cut; live.classList.remove("on");
      // The browser tries again by itself, but not if the answer was no.
      if (source.readyState === EventSource.CLOSED) {
        const s = source; let status = 0; try { status = (await fetch(`/c/${key}/calendar.ics`)).status; } catch {}
        if (status === 404) { source = null; lost(); } else setTimeout(() => { if (source === s) listen(); }, 3000);
      }
    };
    on("all", d => { name = d.name; events.clear(); for (const e of d.events) events.set(e.id, e); remember(); form?.look(); draw(); });
    on("name", d => { if (d.name !== name && d.author !== me) toast(T.renamed(who(d.author), d.name)); name = d.name; remember(); });
    on("people", l => people.replaceChildren(...l.slice(0, 8).map(n => h("span", {class: `k${byName(n)}`, title: n || T.somebody}, [...(n || "?")][0].toUpperCase())), l.length > 8 && h("span", {class: "k7"}, `+${l.length - 8}`) || ""));
    on("put", async e => { const old = events.get(e.id); if (take(e) && !await own(e.id, e.rev)) toast((old ? T.changed : T.put)(who(e.author), e.title)); });
    on("remove", async d => {
      const old = events.get(d.id); if (!old || old.rev > d.rev) return;
      events.delete(d.id); form?.look(); draw(); if (!await own(d.id, 0)) toast(T.removed(who(d.author), old.title));
    });
  }
  /** Whether this browser did it. If it has asked for something about this event, wait for the answer first. */
  async function own(id, rev) { let b = false; if (busy.has(id)) b = await busy.get(id); return mine.has(rev) || (rev === 0 && b === "removed"); }
  function take(e) {
    const old = events.get(e.id); if (old && old.rev >= e.rev) return false;
    events.set(e.id, e); fresh.set(e.id, Date.now()); form?.look(); draw(); return true;
  }
  function lost() { document.body.replaceChildren(h("div", {class: "home"}, h("h1", {}, T.lost), h("p", {}, h("a", {href: "/"}, T.home)))); store.set("recent", store.get("recent", []).filter(r => r.key !== key)); }
  // Browsers allow only six connections to one server. So a tab that nobody looks at gives its own back after a while.
  let away; document.addEventListener("visibilitychange", () => {
    clearTimeout(away);
    if (document.hidden) away = setTimeout(() => { source?.close(); source = null; }, 60000); else if (!source && me) listen();
  });

  // What we tell the server
  function send(act, id, fields) {
    const job = (async () => {
      let a; try { a = await fetch(`/c/${key}/${act}`, {method: "POST", body: new URLSearchParams({...fields, author: me})}); } catch { return {status: 0}; }
      let now = null; if (a.status === 200 || a.status === 409) now = (await a.json()).event;
      if (a.status === 200 && now) { mine.add(now.rev); take(now); }
      return {status: a.status, now};
    })();
    const done = job.then(r => r.status === 200 && (act === "remove" ? "removed" : "put")); busy.set(id, done); done.then(() => { if (busy.get(id) === done) busy.delete(id); });
    return job;
  }
  const put = e => send("put", e.id, {id: e.id, rev: e.rev, title: e.title, start: e.start, stop: e.stop, repeats: e.repeats, till: e.till, color: e.color, note: e.note});
  async function remove(e) {
    const r = await send("remove", e.id, {id: e.id, rev: e.rev});
    if (r.status === 200) { events.delete(e.id); draw(); toast(T.gone, T.undo, async () => { if ((await put({...e, id: newId(), rev: 0})).status !== 200) toast(T.failed); }); }
    return r;
  }
  const newId = () => [...crypto.getRandomValues(new Uint8Array(12))].map(b => b.toString(16).padStart(2, "0")).join("");
  async function rename() { const n = await ask(T.rename, name, T.save); if (n && n !== name && (await send("name", "", {name: n})).status !== 200) toast(T.failed); }

  // Dialogs
  function dialog(...inside) { const d = h("dialog", {}, inside); d.addEventListener("close", () => d.remove()); document.body.append(d); d.showModal(); return d; }
  function ask(what, value, label, why) {
    return new Promise(done => {
      const input = h("input", {value, required: true, maxLength: why ? 40 : 100, "aria-label": what}); let out = null;
      const d = dialog(h("h2", {}, what), h("form", {onsubmit: e => { e.preventDefault(); out = input.value.trim(); if (out) d.close(); }}, why && h("p", {class: "by"}, why), input, h("div", {class: "foot"}, h("span", {class: "gap"}), h("button", {class: "main"}, label))));
      d.addEventListener("close", () => done(out)); input.select();
    });
  }
  function share() {
    const row = value => {
      const input = h("input", {value, readOnly: true, onfocus: () => input.select()});
      const b = h("button", {type: "button", onclick: async () => {
        // Without HTTPS a browser gives no clipboard to a page.
        try { await navigator.clipboard.writeText(value); } catch { input.select(); document.execCommand("copy"); }
        b.textContent = T.copied; setTimeout(() => b.textContent = T.copy, 1500);
      }}, T.copy);
      return h("div", {class: "pair"}, input, b);
    };
    const url = `${location.origin}/c/${key}`;
    const d = dialog(h("h2", {}, T.share), h("form", {method: "dialog"}, h("p", {class: "by"}, T.shareWhy), row(url), h("label", {}, T.feed, row(`${url}/calendar.ics`)), h("div", {class: "foot"}, h("button", {type: "button", class: "bare", onclick: async () => { const n = await ask(T.you, me, T.save, T.youWhy); if (n) { me = n; store.set("me", me); listen(); } }}, `${T.you}: ${me}`), h("span", {class: "gap"}), h("button", {}, T.close))));
  }
  const summary = e => `${e.title}\n${e.start.replace("T", " ")} – ${e.stop.replace("T", " ")}${e.note ? "\n" + e.note : ""}`;

  /** The form for an event: `old`, or a new one like `start`. While it is open, it says when somebody else changes the same. */
  function edit(old, like = {}) {
    let base = old ?? {id: newId(), rev: 0, title: "", start: like.start, stop: like.stop ?? like.start, repeats: "", till: "", color: byName(me), note: ""}, told = false;
    const f = {title: h("input", {maxLength: 200, required: true}), whole: h("input", {type: "checkbox"}), d1: h("input", {type: "date", required: true, min: "1900-01-01", max: "9999-12-30"}), t1: h("input", {type: "time", required: true}), d2: h("input", {type: "date", required: true, min: "1900-01-01", max: "9999-12-30"}), t2: h("input", {type: "time", required: true}),
      repeats: h("select", {}, [["", T.never], ["daily", T.daily], ["weekly", T.weekly], ["monthly", T.monthly], ["yearly", T.yearly]].map(([value, t]) => h("option", {value}, t))), till: h("input", {type: "date", max: "9999-12-30"}), note: h("textarea", {rows: 3, maxLength: 4000})};
    const colors = [...Array(8).keys()].map(i => h("input", {type: "radio", name: "color", value: i, class: `k${i}`, "aria-label": `${T.color} ${i + 1}`}));
    const warn = h("div", {class: "warn", hidden: true, role: "alert"}), till = h("label", {}, T.till, f.till), series = h("p", {class: "by"}, T.series), by = h("p", {class: "by"}), save = h("button", {class: "main"}, T.save);
    const fill = e => {
      f.title.value = e.title; f.whole.checked = isWhole(e); f.d1.value = e.start.slice(0, 10); f.d2.value = e.stop.slice(0, 10); f.t1.value = e.start.slice(11) || "10:00"; f.t2.value = e.stop.slice(11) || "11:00";
      f.repeats.value = e.repeats; f.till.value = e.till; f.note.value = e.note; colors[e.color].checked = true; by.textContent = e.rev ? T.by(who(e.author)) : ""; shape();
    };
    const shape = () => { f.t1.hidden = f.t2.hidden = f.whole.checked; f.t1.disabled = f.t2.disabled = f.whole.checked; till.hidden = !f.repeats.value; series.hidden = !(base.rev && base.repeats); };
    const read = () => { const w = f.whole.checked; return {...base, title: f.title.value.trim(), start: f.d1.value + (w ? "" : "T" + f.t1.value), stop: f.d2.value + (w ? "" : "T" + f.t2.value), repeats: f.repeats.value, till: f.repeats.value ? f.till.value : "", color: +colors.find(c => c.checked).value, note: f.note.value}; };
    const say = (text, bad, ...buttons) => { warn.replaceChildren(text, ...(buttons.length ? [h("div", {class: "foot"}, buttons)] : [])); warn.classList.toggle("no", bad); warn.hidden = false; };
    /** Somebody was faster. `now`: what there is now, or nothing. From here on, to save means to have seen that. */
    const behind = now => {
      if (now) { base = {...base, rev: now.rev}; save.textContent = T.mine; say(T.conflict(who(now.author), summary(now)), false, h("button", {type: "button", onclick: () => { base = now; fill(now); warn.hidden = true; save.textContent = T.save; }}, T.theirs)); }
      else { base = {...base, id: newId(), rev: 0}; save.textContent = T.mine; del.hidden = true; say(T.conflictGone, false); }
    };
    const submit = async ev => {
      ev.preventDefault(); const e = read(); if (!e.title) { f.title.value = ""; f.title.reportValidity(); return; }
      if (e.stop < e.start) return say(T.order, true); if (e.till && e.till < e.start.slice(0, 10)) return say(T.tillOrder, true);
      sending = true; save.disabled = true; const r = await put(e); sending = false; save.disabled = false;
      if (r.status === 200) d.close(); else if (r.status === 409) behind(r.now); else say(T.failed, true);
    };
    const del = h("button", {type: "button", class: "bare danger", hidden: !old, onclick: async () => { sending = true; const r = await remove(base); sending = false; if (r.status === 200) d.close(); else if (r.status === 409) behind(r.now); else say(T.failed, true); }}, T.remove);
    let sending = false, length = 0;
    // To move the start moves the end too.
    const span = () => { length = num(f.d2.value || f.d1.value) - num(f.d1.value) + (f.whole.checked ? 0 : (minutes("0000-00-00T" + f.t2.value) - minutes("0000-00-00T" + f.t1.value)) / 1440); };
    const follow = () => { if (!f.d1.value || !f.t1.value) return; const m = Math.round((num(f.d1.value) + minutes("0000-00-00T" + f.t1.value) / 1440 + Math.max(0, length)) * 1440); if (f.whole.checked) f.d2.value = str(num(f.d1.value) + Math.max(0, Math.round(length))); else { f.d2.value = str(Math.floor(m / 1440)); f.t2.value = clockText(m % 1440); } };
    const d = dialog(h("h2", {}, old ? T.edit : T.add), h("form", {onsubmit: submit, onchange: shape}, warn, h("label", {}, T.title, f.title), h("label", {class: "check"}, f.whole, T.whole), h("div", {class: "two"}, h("label", {}, T.start, h("span", {class: "pair"}, f.d1, f.t1)), h("label", {}, T.stop, h("span", {class: "pair"}, f.d2, f.t2))),
      h("div", {class: "two"}, h("label", {}, T.repeats, f.repeats), till), h("fieldset", {class: "colors"}, colors), h("label", {}, T.note, f.note), series, by, h("div", {class: "foot"}, del, h("span", {class: "gap"}), h("button", {type: "button", onclick: () => d.close()}, T.cancel), save)));
    fill(base); span(); for (const x of [f.d2, f.t2, f.whole]) x.addEventListener("change", span); for (const x of [f.d1, f.t1]) x.addEventListener("change", follow);
    f.title.focus();
    const own = form = {look() { if (sending || !base.rev || told) return; const now = events.get(base.id); if (!now) { told = true; behind(null); } else if (now.rev > base.rev) behind(now); }};
    d.addEventListener("close", () => { if (form === own) form = null; });
  }

  // Moving with the mouse: the whole series goes along
  let drag = null;
  async function move(e, days, start) {
    const shift = s => str(num(s) + days) + s.slice(10); let to = {...e, start: shift(e.start), stop: shift(e.stop), till: e.till && shift(e.till)};
    if (start !== undefined && !isWhole(e)) {
      const long = (num(e.stop) - num(e.start)) * 1440 + minutes(e.stop) - minutes(e.start), a = num(to.start) * 1440 + start, b = a + long, text = m => `${str(Math.floor(m / 1440))}T${clockText(m % 1440)}`; to = {...to, start: text(a), stop: text(b)};
    }
    if (to.start === e.start && to.stop === e.stop) return;
    const r = await put(to); if (r.status === 409) { if (r.now) take(r.now); toast(r.now ? T.changed(who(r.now.author), r.now.title) : T.conflictGone); } else if (r.status !== 200) toast(T.failed);
  }
  /** `where` gives the day, and in the week the minute, on which it is let go. */
  function dropOn(el, where) {
    el.addEventListener("dragover", ev => { if (drag) { ev.preventDefault(); el.classList.add("over"); } });
    el.addEventListener("dragleave", () => el.classList.remove("over"));
    el.addEventListener("drop", ev => { ev.preventDefault(); el.classList.remove("over"); if (!drag) return; const {e, from, grab} = drag; drag = null; document.body.classList.remove("dragging"); const w = where(ev, grab); move(e, w.day - from, w.minute); });
  }
  function chip(e, n, text, css, grabbed = () => 0) {
    const isNew = Date.now() - (fresh.get(e.id) ?? 0) < 2400;
    const b = h("button", {class: `ev k${e.color} ${css}${isNew ? " new" : ""}`, title: summary(e), draggable: true, onclick: ev => { ev.stopPropagation(); edit(events.get(e.id) ?? e); }, ondragend: () => { drag = null; document.body.classList.remove("dragging"); draw(); }}, text);
    b.addEventListener("dragstart", ev => { ev.dataTransfer.setData("text/plain", e.title); ev.dataTransfer.effectAllowed = "move"; drag = {e, from: n, grab: grabbed(ev)}; setTimeout(() => { if (drag) document.body.classList.add("dragging"); }); }); return b;
  }

  // Drawing. Everything is made anew: that is fast enough, and nothing old can stay.
  const label = e => isWhole(e) ? [e.title] : [h("b", {}, e.start.slice(11)), e.title];
  /** Bars for the days from `from` on, in rows, so that none lies over another. */
  function bars(week, list, from, n, top, rows) {
    const used = [], hidden = Array(n).fill(0);
    list.sort((a, b) => a.day - b.day || b.last - a.last || minutes(a.e.start) - minutes(b.e.start) || (a.e.title < b.e.title ? -1 : 1));
    for (const {e, day, last} of list) {
      const a = Math.max(0, day - from), b = Math.min(n - 1, last - from); let r = 0; while (used[r]?.slice(a, b + 1).some(Boolean)) r++;
      (used[r] ??= Array(n).fill(false)).fill(true, a, b + 1);
      const c = chip(e, day, label(e), !isWhole(e) && day === last ? "dot" : "", ev => Math.floor((ev.offsetX + a * week.clientWidth / n) / (week.clientWidth / n)) + from - day);
      Object.assign(c.style, {left: `calc(${a / n * 100}% + 3px)`, width: `calc(${(b - a + 1) / n * 100}% - 6px)`, top: `${top + r * 22}px`}); c.row = r; c.a = a; c.b = b; week.append(c);
    }
    // If there is no room for all, the last row says how many there are.
    if (used.length > rows) {
      for (const c of [...week.querySelectorAll(".ev")]) if (c.row >= rows - 1) { for (let i = c.a; i <= c.b; i++) hidden[i]++; c.remove(); }
      hidden.forEach((k, i) => { if (k) { const m = h("button", {class: "more", onclick: ev => { ev.stopPropagation(); day = from + i; look("week"); }}, T.more(k)); Object.assign(m.style, {left: `${i / n * 100}%`, width: `${100 / n}%`, top: `${top + (rows - 1) * 22}px`}); week.append(m); } });
    }
    return used.length;
  }
  const shown = (from, to) => [...events.values()].flatMap(e => begins(e, from, to).map(day => ({e, day, last: day + lastDay(e) - num(e.start)})));
  function draw() {
    if (drag) return;
    for (const [v, b] of Object.entries(views)) b.setAttribute("aria-pressed", v === view);
    if (view === "month") month(); else week();
  }
  function month() {
    const d = at(day), first = Date.UTC(d.getUTCFullYear(), d.getUTCMonth(), 1) / 864e5, next = Date.UTC(d.getUTCFullYear(), d.getUTCMonth() + 1, 1) / 864e5, from = weekOf(first), count = Math.ceil((next - from) / 7), now = todayNum(), all = shown(from, from + count * 7 - 1);
    range.textContent = show(day, {year: "numeric", month: "long"});
    const weeks = h("div", {class: "weeks"});
    main.replaceChildren(h("div", {class: "names"}, [...Array(7).keys()].map(i => h("div", {}, show(from + i, {weekday: "short"})))), weeks);
    const rows = [...Array(count).keys()].map(w => {
      const row = h("div", {class: "week"}, [...Array(7).keys()].map(i => {
        const n = from + w * 7 + i, c = h("div", {class: `day${n === now ? " today" : ""}${n < first || n >= next ? " other" : ""}${[0, 6].includes(weekday(n)) ? " weekend" : ""}`, onclick: () => edit(null, {start: str(n)})}, h("button", {class: "num", "aria-label": `${T.add}: ${show(n, {dateStyle: "long"})}`}, at(n).getUTCDate()));
        dropOn(c, (_, grab) => ({day: n - grab})); return c;
      })); weeks.append(row); return row;
    });
    rows.forEach((row, w) => { const a = from + w * 7; bars(row, all.filter(x => x.day <= a + 6 && x.last >= a), a, 7, 27, Math.max(1, Math.floor((row.clientHeight - 27) / 22))); });
  }
  function week() {
    const n = narrow() ? 3 : 7, from = narrow() ? day : weekOf(day), now = todayNum(), all = shown(from, from + n - 1), days = [...Array(n).keys()].map(i => from + i);
    range.textContent = new Intl.DateTimeFormat(locale, {year: "numeric", month: "long", day: "numeric", timeZone: "UTC"}).formatRange(at(from), at(from + n - 1));
    const top = main.querySelector(".scroll")?.scrollTop ?? 0, long = x => isWhole(x.e) || x.last > x.day;
    const heads = h("div", {class: "heads"}, h("div", {class: "names"}, days.map(d => h("div", {class: d === now ? "today" : ""}, show(d, {weekday: "short"}), h("span", {class: "num"}, at(d).getUTCDate())))));
    const strip = h("div", {class: "week"}, days.map(d => { const c = h("div", {class: "day", onclick: () => edit(null, {start: str(d)})}); dropOn(c, (_, grab) => ({day: d - grab})); return c; })); heads.append(strip);
    const hours = h("div", {class: "hours"}, h("div")), scroll = h("div", {class: "scroll"}, hours); main.style.setProperty("--n", n); main.replaceChildren(heads, scroll);
    strip.style.height = `${Math.max(1, bars(strip, all.filter(long), from, n, 3, 1e9)) * 22 + 6}px`;
    for (let i = 1; i < 24; i++) { const l = h("span", {class: "at"}, clockText(i * 60)); l.style.top = `${i * 48}px`; hours.append(l); }
    for (const d of days) {
      const minuteOf = ev => Math.max(0, Math.min(1425, Math.floor((ev.clientY - col.getBoundingClientRect().top) / 48 * 4) * 15));
      const col = h("div", {class: "col", onclick: ev => { const m = Math.min(1380, Math.floor(minuteOf(ev) / 30) * 30); edit(null, {start: `${str(d)}T${clockText(m)}`, stop: m === 1380 ? `${str(d + 1)}T00:00` : `${str(d)}T${clockText(m + 60)}`}); }});
      dropOn(col, (ev, grab) => ({day: d, minute: Math.max(0, Math.min(1425, Math.round(((ev.clientY - col.getBoundingClientRect().top) / 48 * 60 - (grab || 0)) / 15) * 15))}));
      const list = all.filter(x => !long(x) && x.day === d).map(x => { const a = minutes(x.e.start), b = num(x.e.stop) > num(x.e.start) ? 1440 : minutes(x.e.stop); return {...x, a, b: Math.max(b, a + 25)}; }).sort((x, y) => x.a - y.a || y.b - x.b);
      // Those that are at the same time stand side by side.
      let group = [], end = -1; const flush = () => { const width = Math.max(...group.map(x => x.place)) + 1; for (const x of group) {
        const c = chip(x.e, d, [h("span", {}, x.e.title), h("b", {}, `${x.e.start.slice(11)} – ${x.e.stop.slice(11)}`)], "", ev => ev.offsetY / 48 * 60);
        Object.assign(c.style, {top: `${x.a / 60 * 48}px`, height: `${(Math.min(1440, x.b) - x.a) / 60 * 48 - 1}px`, left: `${x.place / width * 100}%`, width: `calc(${100 / width}% - 4px)`}); col.append(c); } group = []; };
      for (const x of list) { if (x.a >= end && group.length) flush(); const taken = group.filter(y => y.b > x.a).map(y => y.place); x.place = 0; while (taken.includes(x.place)) x.place++; end = group.length ? Math.max(end, x.b) : x.b; group.push(x); }
      if (group.length) flush();
      if (d === now) { const t = new Date(), l = h("div", {class: "now"}); l.style.top = `${(t.getHours() * 60 + t.getMinutes()) / 60 * 48}px`; col.append(l); }
      hours.append(col);
    }
    heads.style.paddingRight = `${scroll.offsetWidth - scroll.clientWidth}px`; scroll.scrollTop = scrolled ? top : 7 * 48 - 10; scrolled = true;
  }

  (async () => { draw(); while (!me) me = await ask(T.you, "", T.go, T.youWhy) ?? ""; store.set("me", me); if (!source) listen(); })();
}
"###

end calendar
