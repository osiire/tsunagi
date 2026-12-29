module
public import Tsunagi
public import TsunagiPdf
/-! `invoice FONT TO`: writes an invoice in Japanese as a PDF, with 60 rows on three pages. FONT is a TrueType font with Japanese in it, such as `ipaexg.ttf`. What is on the invoice is made up. -/

public section
open Tsunagi

structure Item where
  name : String
  count : Nat
  unit : String
  price : Decimal
def Item.sum (i : Item) : Decimal := i.price * (i.count : Decimal)

/-- `1234567` as `1,234,567`. -/
def commas (n : Decimal) : String :=
  let l := (n.round 0).text.toList
  let (sign, l) := match l with | '-' :: l => ("-", l) | l => ("", l)
  sign ++ String.ofList ((List.range l.length).zip l |>.flatMap fun (i, c) => if i > 0 && (l.length - i) % 3 == 0 then [',', c] else [c])

def items : List Item := (List.range 60).map fun i => match i % 4 with
  | 0 => ⟨s!"システム開発支援（第{i / 4 + 1}期）", 1, "式", 480000⟩
  | 1 => ⟨"サーバー保守、監視および障害時の一次対応（平日9時から18時まで。休日の対応は別途お見積りします。）", 3, "か月", 35000⟩
  | 2 => ⟨"ノートPC Model-X1 (16GB / 512GB)", i + 1, "台", 128500⟩
  | _ => ⟨"お値引き", 1, "式", -12000⟩

def small : pdf.Style := { size := 9 }
def invoice (items : List Item) (fonts : Array pdf.Font) : Except String pdf.Document := do
  let paper := pdf.Paper.a4
  let room := paper.room
  let sum := (items.map Item.sum).sum
  let tax := (sum * 0.10).round 0 .down
  let (to, _) ← pdf.paragraph fonts { size := 13 } .left 0 0 260 "株式会社つなぎ商事　御中"
  let (sender, _) ← pdf.paragraph fonts small .right (room - 200) 0 200 "請求番号 2026-0042\n発行日 2026年12月29日\n\n見本ソフトウェア株式会社\n〒100-0000 東京都千代田区見本町1-2-3"
  let (total, _) ← pdf.paragraph fonts { size := 15 } .left 8 62 240 s!"ご請求金額　¥{commas (sum + tax)}"
  let blue : pdf.Color := ⟨31, 78, 121⟩
  let table : pdf.Table := {
    columns := [
      { title := "No.", width := 28, align := .right }, { title := "品名", width := room - 253 }, { title := "数量", width := 40, align := .right },
      { title := "単位", width := 40, align := .center }, { title := "単価", width := 65, align := .right }, { title := "金額", width := 80, align := .right }]
    rows := (List.range items.length).zip items |>.map fun (i, x) => [toString (i + 1), x.name, toString x.count, x.unit, commas x.price, commas x.sum]
    foot := [["", "小計", "", "", "", commas sum], ["", "消費税（10%）", "", "", "", commas tax], ["", "合計", "", "", "", commas (sum + tax)]]
    style := small
    border := some { color := .gray 140 } }
  let pages ← pdf.flow fonts paper [
      .text "請求書" { size := 22, color := blue } .center,
      .space 16,
      .marks 100 (to ++ sender ++ [.box 0 58 250 32 none (some { width := 1, color := blue })] ++ total),
      .space 12,
      .table table,
      .space 12,
      .text "お支払い期限は2027年1月31日です。恐れ入りますが、振込手数料は御社でご負担くださいますようお願いいたします。" small]
    fun page pages => (·.1) <$> pdf.paragraph fonts small .center 0 (paper.height - pdf.mm 15) paper.width s!"{page} / {pages} ページ"
  return { fonts, pages, title := "請求書 2026-0042", author := "見本ソフトウェア株式会社" }

/-- With many rows it takes a while, so another thread does it. -/
tsu function draw (font : bytes) -> ok (data : bytes) | bad (why : text) apart :=
  match do ((← invoice items #[← pdf.Font.read font]).file) with
  | .ok data => ok data
  | .error e => bad (e ++ "\n")
tsu function files (arguments : texts) -> ok (font : text, to : text) | bad := match arguments with | [font, to] => ok font to | _ => bad

tsu main (outside : outside)
  arguments
    | err => exit status=9
  files
    | bad => print text="invoice FONT TO\n"; exit status=2
  placeOf text=font path=from_
    | bad => print text="FONT is not the name of a file\n"; exit status=2
  placeOf text=to path=to_
    | bad => print text="TO is not the name of a file\n"; exit status=2
  loadFile path=from_ data=font
    | missing | err => print text="cannot read FONT\n"; exit status=1
  draw
    | bad => print text=why; exit status=1
  saveFile path=to_
    | err => print text="cannot write TO\n"; exit status=1
  exit status=0
