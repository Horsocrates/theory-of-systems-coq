// Часть XI, шаг 6, страницы (2026-12-01): 22 правки глав XI.5 и XI.6 — соответствие Галуа и движок
// неразрешимости (места 5.1–5.3, 6.4, 6.6; вопросы 1–3 — варианты 1). Запускать ПОСЛЕ внесения правок.
// Формализация — новые src/algebra/GaloisCorrespondenceQ23.v и src/algebra/PermutationGroups.v;
// классификация автоморфизмов — src/algebra/FieldQ23.v (шаг 1). Прежние файлы не менялись.
// Запуск: node patch-p11-step-06-pages.cjs  (затем relocate + merge по part11-ch05, -ch06). Повторяем.
// Внимание: L() превращает знак «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const DONE = 'исправлено 01.12 (Часть XI, шаг 6, слово автора)';
const KEPT = DONE + ' (формализацией; текст фразы не менялся): ';
const CL = 'Closed under the global context';
const GC = 'src/algebra/GaloisCorrespondenceQ23.v';
const PG = 'src/algebra/PermutationGroups.v';
const FQ = 'src/algebra/FieldQ23.v';
const SG = 'src/algebra/SolvableGroup.v';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const norm = (s) => (s || '').replace(/\s+/g, ' ').trim();
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/Направления/Математика/Том Математика/11 Алгебра, поля, Галуа/';
const page = (f) => norm(fs.readFileSync(LIVE + f, 'utf8'));
const PAGE5 = page('05 Группа Галуа конкретное соответствие и неразрешимость квинтики.md');
const PAGE6 = page('06 Синтез и карта границ.md');
const on = (P, name) => (c) => { if (!P.includes(norm(c))) throw new Error('цитаты нет на странице ' + name + ': ' + c.slice(0, 80)); return c; };
const on5 = on(PAGE5, 'XI.5'), on6 = on(PAGE6, 'XI.6');

function open(name) {
  const p = path.join(__dirname, name + '.json');
  const j = JSON.parse(fs.readFileSync(p, 'utf8'));
  let n = 0, added = 0;
  const pick = (prefix, th, file) => {
    const hit = j.records.filter((r) => norm(r.claim).startsWith(prefix)
      && (th === undefined || (th === null ? !r.theorem : r.theorem === th))
      && (file === undefined || r.file === file));
    if (hit.length > 1) throw new Error(name + ': не одна запись: ' + prefix + ' / ' + th);
    return hit[0];
  };
  // правка считается, только если запись действительно изменилась
  const fix = (prefix, th, fields, file) => {
    const r = pick(prefix, th, file); if (!r) return;
    const before = JSON.stringify(r); Object.assign(r, { verdict: 'ok' }, fields);
    if (JSON.stringify(r) !== before) n++;
  };
  // только примечание (и то, что передано), вердикт не трогается
  const renote = (prefix, th, fields, file) => {
    const r = pick(prefix, th, file); if (!r) throw new Error(name + ': нет записи: ' + prefix + ' / ' + th);
    const before = JSON.stringify(r); Object.assign(r, fields);
    if (JSON.stringify(r) !== before) n++;
  };
  const claimOf = (prefix) => { const r = j.records.find((x) => norm(x.claim).startsWith(prefix)); if (!r) throw new Error(name + ': нет записи с началом: ' + prefix); return r.claim; };
  const add = (rec) => {
    if (j.records.some((r) => (r.theorem || null) === (rec.theorem || null) && (r.file || null) === (rec.file || null) && norm(r.claim) === norm(rec.claim))) return;
    j.records.push(Object.assign({ line: 0, page_price: '', verdict: 'ok', note: '' }, rec)); added++;
  };
  const save = () => {
    const seen = new Set(); const before = j.records.length;
    j.records = j.records.filter((r) => { const k = (r.theorem || '') + '|' + (r.file || '') + '|' + norm(r.claim); if (seen.has(k)) return false; seen.add(k); return true; });
    if (before !== j.records.length) console.log(name + '.json: снято дублей ' + (before - j.records.length));
    fs.writeFileSync(p, JSON.stringify(j, null, 1) + '\n');
    console.log(name + '.json: изменено ' + n + ', добавлено ' + added + ', всего ' + j.records.length + ', не «верно» ' + j.records.filter((r) => r.verdict !== 'ok').length);
  };
  return { j, fix, renote, add, claimOf, save };
}

// --- утверждения (номера строк — по src)
// GaloisCorrespondenceQ23.v, FieldQ23.v
const N_V4 = 'galois_group_is_V4 (GaloisCorrespondenceQ23.v:134): forall f : E -> E, Q_alg_endo f -> exists g : V4, (forall u, Eeq (f u) (act g u)) /\\ forall g\' : V4, (forall u, Eeq (f u) (act g\' u)) -> g\' = g. V4 — тип из четырёх элементов (:84), act — действие (:86); Q_alg_endo — отображение, согласованное с равенством, сохраняющее сложение, умножение и ℚ (FieldQ23.v:478). Из galois_group_exactly_four (FieldQ23.v:520) и act_faithful (:123). ' + CL + '.';
const N_EX4 = 'galois_group_exactly_four (FieldQ23.v:520): forall f : E -> E, Q_alg_endo f -> (forall u, Eeq (f u) (a_id u)) \\/ (forall u, Eeq (f u) (a_sig u)) \\/ (forall u, Eeq (f u) (a_tau u)) \\/ (forall u, Eeq (f u) (a_st u)). ' + CL + '.';
const N_FIVE = 'v4_subgroups_exactly_five (GaloisCorrespondenceQ23.v:182): forall S : V4 -> bool, is_subgroup S <-> (same S H_id \\/ same S H_sig \\/ same S H_tau \\/ same S H_st \\/ same S H_all); is_subgroup S := S v_id = true /\\ forall g h, S g = true -> S h = true -> S (v4_mul g h) = true (:152). ' + CL + '.';
const N_SUBF = 'Fix_is_subfield (GaloisCorrespondenceQ23.v:425): forall S, Q_subalgebra (Fix S) /\\ (forall u, ~ Eeq u Ezero -> Fix S u -> Fix S (Einv u)); Fix S u := forall g, S g = true -> fixed_by (act g) u (:206); Q_subalgebra (:388) — согласовано с равенством, содержит ℚ, замкнуто относительно сложения и умножения. ' + CL + '.';
const N_STAB = 'Stab_Fix (GaloisCorrespondenceQ23.v:302): forall S : V4 -> bool, is_subgroup S -> forall g : V4, Stab (Fix S) g <-> S g = true; Stab K g := forall u, K u -> fixed_by (act g) u (:214). ' + CL + '.';
const N_REV = 'galois_inclusion_reversing (GaloisCorrespondenceQ23.v:339): forall S S\' : V4 -> bool, is_subgroup S -> is_subgroup S\' -> ((forall g, S g = true -> S\' g = true) <-> (forall u, Fix S\' u -> Fix S u)). ' + CL + '.';
const N_STRICT = 'galois_links_strict (GaloisCorrespondenceQ23.v:363): шесть пар «лежит в неподвижном множестве меньшей подгруппы и не лежит в неподвижном множестве большей» со свидетелями r2, r3, r6 (√2, √3, √6). ' + CL + '.';
const N_INTER = 'intermediate_classification (GaloisCorrespondenceQ23.v:694): forall K : E -> Prop, Q_subalgebra K -> (K r2 \\/ ~ K r2) -> (K r3 \\/ ~ K r3) -> (K r6 \\/ ~ K r6) -> (forall u, K u <-> Fix H_id u) \\/ (forall u, K u <-> Fix H_sig u) \\/ (forall u, K u <-> Fix H_tau u) \\/ (forall u, K u <-> Fix H_st u) \\/ (forall u, K u <-> Fix H_all u). Посылка — подалгебра (поле ею является); три посылки о корнях — разрешимость трёх вопросов. intermediate_closed (:722): такая K замкнута относительно обратного, и K u <-> FixP (Stab K) u. ' + CL + '.';
const N_SYN = 'galois_correspondence_Q23 (GaloisCorrespondenceQ23.v:746) — конъюнкция шести утверждений: группа симметрий есть V4; подгрупп ровно пять; неподвижное множество подгруппы — подполе; Stab (Fix S) = S; включение обращается в обе стороны; промежуточная подалгебра при посылке о трёх корнях есть неподвижное множество одной из пяти подгрупп. ' + CL + '.';
const N_COORD = 'В координатах (Fix_H_id … Fix_H_all, GaloisCorrespondenceQ23.v:234–267): Fix H_sig u <-> c1 u == 0 /\\ c3 u == 0 (ℚ[√3]); Fix H_tau u <-> c2 u == 0 /\\ c3 u == 0 (ℚ[√2]); Fix H_st u <-> c1 u == 0 /\\ c2 u == 0 (ℚ[√6]); Fix H_all u <-> c1 u == 0 /\\ c2 u == 0 /\\ c3 u == 0 (ℚ); Fix H_id — всё E.';
const N_OLDINC = 'correspondence_inclusion_reversing (GaloisQ23.v:187): forall u, (c1 u == 0 /\\ c2 u == 0 /\\ c3 u == 0) -> (c1 u == 0 /\\ c3 u == 0) — одно включение в координатах. ' + CL + '.';
// PermutationGroups.v
const N_NODEC = 'perfect_nonabelian_not_solvable_nodec (PermutationGroups.v:165): forall G : GroupStr, Perfect G -> NonAbelianFull G -> ~ Solvable G. В прежних perfect_nonabelian_not_solvable (SolvableGroup.v:242) и quintic_galois_group_not_solvable (:258) стоит ещё посылка forall a b, a = b \\/ a <> b. ' + CL + '.';
const N_A5P = 'A5_perfect (PermutationGroups.v:460): Perfect A5, где A5 : GroupStr (:421) — чётные перестановки пяти точек (пятёрки образов Perm5, :231; признак evenperm, :302). Доказано перебором: всякая чётная перестановка есть коммутатор двух чётных (A5_all_commutators, :443). ' + CL + '.';
const N_A5NS = 'A5_not_solvable (PermutationGroups.v:488): ~ Solvable A5 — из perfect_nonabelian_not_solvable_nodec (:165), A5_perfect (:460), A5_nonabelian (:481). ' + CL + '.';
const N_S5D = 'S5_derived_is_A5 (PermutationGroups.v:535): IsDerived S5 (fullS S5) A5sub — всякий коммутатор двух перестановок чётен (S5_comm_even, :509), и всякая чётная перестановка есть коммутатор. ' + CL + '.';
const N_S5NS = 'S5_not_solvable (PermutationGroups.v:555): ~ Solvable S5 — из derived_perfect_not_solvable (:176), S5_derived_is_A5 (:535), A5sub_perfect (:526). S5 не совершенна: S5_not_perfect (:564). ' + CL + '.';
const N_DPNS = 'derived_perfect_not_solvable (PermutationGroups.v:176): forall G (H D : SubGrp G), IsDerived G H D -> IsDerived G D D -> (exists x, mem G D x /\\ x <> gid G) -> ~ SolvableFrom G H. ' + CL + '.';
const N_CARD = 'S5_has_120_elements (PermutationGroups.v:425): всякий элемент S5 лежит в списке okl isperm, список без повторений, его длина 120; A5_has_60_elements (:434): то же для A5 и 60. S5 и A5 — записи GroupStr (:411, :421), построенные общей постройкой PG (:387). ' + CL + '.';
const N_S3 = 's3_six_distinct (PermutationGroups.v:86): NoDup (map s3_image s3_all); s3_arrangements_complete (:94): всякая тройка попарно различных точек из {1, 2, 3} есть образ одной из шести; s3_closed (:117): forall p q, In p s3_all -> In q s3_all -> exists r, In r s3_all /\\ forall n, perm_compose p q n = r n; s3_order_is_length (:126): GaloisGroup.s3_order = length s3_all. ' + CL + '.';
const N_ENG = 'quintic_group_engine (PermutationGroups.v:576) — конъюнкция: движок без посылки о равенстве; Perfect A5, NonAbelianFull A5, ~ Solvable A5; IsDerived S5 (fullS S5) A5sub, IsDerived S5 A5sub A5sub; ~ Solvable S5, ~ Perfect S5; длины списков 120 и 60. ' + CL + '.';
const N_TRIV = 'perfect_and_solvable_exists (PermutationGroups.v:209): exists G : GroupStr, Perfect G /\\ Solvable G (тривиальная группа): без слова «нетривиальная» утверждение неверно.';
const N_CLASSIC = 'Вне формализации: что группа Галуа общей квинтики (или конкретного многочлена) есть S₅; равносильность «решается в радикалах ⇔ группа разрешима» (определений «группа Галуа многочлена» и «разрешимо в радикалах» в src/algebra нет); простота A₅.';

// ================================================================ глава XI.5
{
  const { fix, renote, add, claimOf, save } = open('part11-ch05');
  const C19 = on5(L('Точный — *конкретная таблица соответствия* для $ℚ[¤sqrt2,¤sqrt3]$ и *групповой движок* неразрешимости как теорема, посылка которой выполнена на предъявленной группе $A_5$.[^1]'));
  const C21A = on5(L('соответствие *конкретно* (для $ℚ[¤sqrt2,¤sqrt3]$, не абстрактное соответствие $L/K¤mapsto¤Aut(L/K)$ для произвольного $L/K$); движок неразрешимости *полон*, и его посылка проверена: $A_5$ совершенна, поэтому $A_5$ и $S_5$ не разрешимы;'));
  const C21B = on5(L('полной теоремы Абеля–Руффини в общем виде нет — что группа общей квинтики есть $S_5$ и что решение в радикалах равносильно разрешимости группы, остаётся классическим чтением.'));
  const C27 = on5(L('движок неразрешимости (совершенная нетривиальная$ ¤Rightarrow$ не разрешима)'));
  const C33 = on5(L('Предъявлены четыре автоморфизма, каждый задан *явной* формулой на координатах, и доказано, что других нет — они исчерпывают $¤Gal(E/ℚ)$:[^2]'));
  const C71A = on5('Чем больше подгруппа, тем меньше неподвижное поле: обращение включения доказано для всех пар подгрупп и в обе стороны, и подгруппа восстанавливается по своему неподвижному полю.');
  const C71B = on5(L('Таблица полна с обеих сторон: у $V_4$ ровно пять подгрупп, и всякое промежуточное поле, для которого решено, лежат ли в нём $¤sqrt2$, $¤sqrt3$, $¤sqrt6$, есть одно из пяти.[^5]'));
  const C121A = on5('Группы $S_5$ и $A_5$ предъявлены целиком — списками из $120$ и $60$ перестановок, — и посылка движка на них проверена: всякая чётная перестановка пяти точек есть коммутатор двух чётных, значит $A_5$ совершенна.');
  const C121B = on5('Движок даёт: $A_5$ не разрешима; а так как производная подгруппа $S_5$ есть $A_5$, не разрешима и $S_5$.[^11]');
  const C121C = on5('В *классическом чтении* отсюда следует, что общая квинтика не решается в радикалах: её группа Галуа есть $S_5$, а решение в радикалах равносильно разрешимости группы — эти два звена формализацией не покрыты.');
  const C126A = on5(L('Сам *движок* (совершенная нетривиальная$ ¤Rightarrow$ не разрешима) доказан полностью, и его посылка «$A_5$ совершенна» не принята, а *проверена* перебором на 60 элементах; *простота* $A_5$ (перебор нормальных подгрупп) для этого не понадобилась и не доказывается.'));
  const C126B = on5('Неразрешимость $A_5$ и $S_5$ — теоремы, *0 аксиом*, а не флаг `s5_is_solvable := false`.');
  const C126C = on5('Граница — два классических звена: что группа общей квинтики есть $S_5$ и что решение в радикалах равносильно разрешимости группы.');
  const C135 = on5('Теорема (0 аксиом): совершенная неабелева/нетривиальная не разрешима. Применение к квинтике: $A_5$ совершенна и $A_5$ — коммутант $S_5$ (доказано перебором), поэтому $S_5$ не разрешима; классическим чтением остаётся, что группа общей квинтики есть $S_5$ и что решение в радикалах равносильно разрешимости группы; сам движок полон.*');
  const C150 = on5('**Корректность.** Соответствие корректно: каждый автоморфизм — гомоморфизм, неподвижный на $ℚ$; неподвижные подполя вычислены; включение обращается (для всех пар подгрупп, в обе стороны). Движок корректен: разрешимость определена через производный ряд, и совершенство даёт строгую неразрешимость.');
  const C155A = on5(L('Явную таблицу соответствия $V_4¤leftrightarrow$ подполя для $ℚ[¤sqrt2,¤sqrt3]$ — в обе стороны и с доказанной полнотой (при посылке о трёх корнях).'));
  const C155B = on5('Конкретную некоммутативную $S_3$; группы $S_5$ и $A_5$ целиком ($120$ и $60$ элементов).');
  const C155C = on5(L('Настоящий движок: совершенная неабелева$ ¤Rightarrow$ не разрешима; абелева$ ¤Rightarrow$ разрешима; $A_5$ совершенна, $S_5$ не разрешима.'));
  const C155D = on5('Неразрешимость общей квинтики — классическое чтение поверх этих теорем.');
  const C165 = on5(L('*(а)* Соответствие построено для *конкретного* $ℚ[¤sqrt2,¤sqrt3]$ — с классификацией автоморфизмов и таблицей в обе стороны; полнота списка промежуточных полей доказана при посылке, что о $¤sqrt2$, $¤sqrt3$, $¤sqrt6$ решено, лежат ли они в поле; абстрактное соответствие $L/K¤mapsto¤Aut(L/K)$ для произвольного $L/K$ и Основная теорема в полной общности — не построены.'));
  const C168 = on5(L('*(б)* Движок неразрешимости полон (совершенная нетривиальная$ ¤Rightarrow$ не разрешима, 0 аксиом) и применён: совершенность $A_5$ доказана перебором, $S_5$ не разрешима; простота $A_5$ не доказывается — движку она не нужна.'));
  const C176 = on5('неразрешимость — совершенное ядро (движок, 0 аксиом; совершенность $A_5$ доказана).');
  const C181 = on5(L('*Соответствие Галуа* для $ℚ[¤sqrt2,¤sqrt3]$ — не совпадение счётчиков, а сами четыре автоморфизма, группа $V_4$, вычисленные неподвижные подполя и обращающее порядок сопоставление подгруппа$ ¤leftrightarrow$ подполе (таблица доказана в обе стороны; полнота списка полей — при посылке о трёх корнях).'));
  const C184 = on5('*Неразрешимость квинтики* — не флаг, а движок: разрешимость через производный ряд, теорема «совершенная неабелева/нетривиальная не разрешима» (0 аксиом); совершенность $A_5$ и неразрешимость $S_5$ доказаны, к общей квинтике они прилагаются классическим чтением.');
  const F1B = on5('Соответствие в обе стороны — `algebra/GaloisCorrespondenceQ23.v`; группы $S_5$, $A_5$ и применение движка — `algebra/PermutationGroups.v` (0 аксиом).');
  const F2 = on5('Файл проверяет их действие, гомоморфность (`sig_add`/`sig_mul` и т. д.), неподвижность на $ℚ$ (`base_fixed_by_all`), композиции и неподвижные подполя; *классификация* «любое отображение, сохраняющее сложение, умножение и $ℚ$, — одно из этих четырёх» — `galois_group_exactly_four` (`algebra/FieldQ23.v`).');
  const F3B = on5('Полная таблица умножения — `V4_table` (`algebra/FieldQ23.v`); законы группы и согласованность действия с умножением — `v4_group_laws`, `act_mul` (`algebra/GaloisCorrespondenceQ23.v`).');
  const F5A = on5('`algebra/GaloisCorrespondenceQ23.v`: группа симметрий есть $V_4$ (`galois_group_is_V4`);');
  const F5B = on5('у неё ровно пять подгрупп (`v4_subgroups_exactly_five`);');
  const F5C = on5('неподвижное множество подгруппы — подполе (`Fix_is_subfield`);');
  const F5D = on5('симметрии, оставляющие на месте неподвижное поле подгруппы, суть сама подгруппа (`Stab_Fix`);');
  const F5E = on5('включение обращается для всех пар подгрупп и в обе стороны (`galois_inclusion_reversing`), все шесть звеньев решётки строгие (`galois_links_strict`);');
  const F5F = on5(L('промежуточная подалгебра, для которой решено, лежат ли в ней $¤sqrt2$, $¤sqrt3$, $¤sqrt6$, есть неподвижное поле одной из пяти подгрупп (`intermediate_classification`);'));
  const F5G = on5('свод — `galois_correspondence_Q23`.');
  const F5H = on5('Посылка о трёх корнях — три вопроса «лежит ли»; без неё понадобился бы закон исключённого третьего.');
  const F5I = on5('Прежняя `correspondence_inclusion_reversing` (`GaloisQ23.v`) — одно включение, записанное в координатах.');
  const F6A = on5(L('`GaloisGroup.v`: `perm_compose`, `transpose`, `s3_non_commutative` (со свидетелями `s3_12_23_at_1`${}=2$ против `s3_23_12_at_1`${}=3$); `s3_order`${}=6$'));
  const F6B = on5('и это число перестановок: шесть перестановок файла дают шесть разных расстановок трёх точек, других расстановок нет, и произведение любых двух из шести — снова одна из шести (`s3_six_distinct`, `s3_arrangements_complete`, `s3_closed`, `s3_order_is_length`, `algebra/PermutationGroups.v`).');
  const F7B = on5('Сами группы построены в `algebra/PermutationGroups.v`: `S5` и `A5` — записи `GroupStr` с ровно $120$ и $60$ элементами (`S5_has_120_elements`, `A5_has_60_elements`);');
  const F7C = on5('простота $A_5$ там не доказывается — движку достаточно совершенности.');
  const F11A = on5('`algebra/PermutationGroups.v`: *совершенная неабелева группа не разрешима* — `perfect_nonabelian_not_solvable_nodec` (в прежней `quintic_galois_group_not_solvable`, `SolvableGroup.v`, стоит ещё посылка о разрешимости равенства; она не нужна).');
  const F11B = on5('$A_5$ совершенна — `A5_perfect`; $A_5$ не разрешима — `A5_not_solvable`; производная подгруппа $S_5$ есть $A_5$ — `S5_derived_is_A5`; $S_5$ не разрешима — `S5_not_solvable` (через `derived_perfect_not_solvable`); свод — `quintic_group_engine`.');
  const F11C = on5('Связка «общая квинтика имеет группу $S_5$» и равносильность «решение в радикалах — разрешимая группа» не формализованы: классическое чтение.');

  // --- стр. 14: «настоящее соответствие»
  fix(L('**Настоящее соответствие Галуа для $ℚ[¤sqrt2,¤sqrt3]$.**'), null,
    { theorem: 'galois_correspondence_Q23', file: GC, assumptions: CL,
      note: KEPT + 'таблица стояла комментарием и четырьмя леммами о неподвижных множествах; теперь — ' + N_SYN });

  // --- стр. 19–24: вступление
  fix('Точный — *конкретная таблица соответствия* для', null,
    { claim: C19, theorem: 'A5_perfect', file: PG, assumptions: CL,
      note: DONE + ': «при явной посылке» → «посылка выполнена на A₅». Посылки движка perfect_nontrivial_not_solvable (SolvableGroup.v:216) — совершенность и нетривиальность; пример: ' + N_A5P });
  fix('соответствие *конкретно* (для', null,
    { claim: C21A, theorem: 'A5_not_solvable', file: PG, assumptions: CL,
      note: DONE + ': «простота A₅ входит как явная посылка, а не выводится» → «посылка проверена». ' + N_A5NS + ' ' + N_S5NS });
  add({ theorem: 'S5_not_solvable', file: PG, assumptions: CL, claim: C21A, note: N_S5NS });
  add({ theorem: null, file: null, claim: C21B, note: DONE + ': граница названа. Верно. ' + N_CLASSIC });

  // --- стр. 27: курсивная строка вступления (вопрос 3 — вариант 1)
  fix('движок неразрешимости (совершенная$', null,
    { claim: C27, theorem: 'perfect_nontrivial_not_solvable', file: SG, assumptions: CL,
      note: DONE + ' (вопрос 3 — вариант 1): добавлено «нетривиальная». perfect_nontrivial_not_solvable (SolvableGroup.v:216): forall H, IsDerived H H -> (exists x, mem H x /\\ x <> gid G) -> ~ SolvableFrom H. ' + N_TRIV + ' Closed under the global context.' });

  // --- стр. 33–35: автоморфизмов ровно четыре
  fix('Предъявлены четыре стандартных автоморфизма', null,
    { claim: C33, theorem: 'galois_group_exactly_four', file: FQ, assumptions: CL,
      note: DONE + ': «в математическом чтении они исчерпывают» → «доказано, что других нет». ' + N_EX4 + ' ' + N_V4 });
  renote(L('Возьмём поле $E=ℚ[¤sqrt2,¤sqrt3]$ из 11.1'), null,
    { note: 'Record E := mkE { c0 c1 c2 c3 : Q } (GaloisQ23.v:28), равенство Eeq покоординатное (:31), Eadd (:34), Emul (:38). Что E — поле, доказано на шаге 1 Части XI: E_is_field, E_field (algebra/FieldQ23.v:259, :277).' });
  renote('Каждый — инволюция (', 'sig_invol',
    { note: 'sig_invol, tau_invol, st_invol (:103–110); sig_tau_eq_st, tau_sig_eq_st (:113–117); V4_abelian (:120). Полная таблица умножения — V4_table (algebra/FieldQ23.v:552); V4 как тип с законами группы и действием, согласованным с умножением, — v4_group_laws, act_mul (algebra/GaloisCorrespondenceQ23.v:99, :111). Closed under the global context.' });
  renote('Главное — *неподвижные подполя* здесь не постулированы, а *вычислены*.', 'fix_sig_iff',
    { note: 'fix_sig_iff (:132): fixed_by a_sig u <-> (c1 u == 0 /\\ c3 u == 0); так же fix_tau_iff (:140), fix_st_iff (:148), fix_V4_iff (:156). ℚ[√3] здесь — множество четвёрок с c1 = c3 = 0. Что неподвижные множества — подполя (замкнуты относительно сложения, умножения и обратного): Fix_is_subfield (algebra/GaloisCorrespondenceQ23.v:425). Closed under the global context.' });
  fix('Отсюда *явная таблица* соответствия Галуа', null,
    { theorem: 'v4_subgroups_exactly_five', file: GC, assumptions: CL,
      note: KEPT + '«пять подгрупп» — ' + N_FIVE + ' ' + N_COORD + ' «Пять промежуточных полей» — intermediate_classification (:694), при посылке о трёх корнях.' });

  // --- стр. 71–73 (место 5.1)
  fix('Чем больше подгруппа, тем меньше неподвижное поле; обращение включения проверено', 'correspondence_inclusion_reversing',
    { claim: C71A, theorem: 'galois_inclusion_reversing', file: GC, assumptions: CL,
      note: DONE + ': вместо одного звена, записанного законом «из A, B и C следует A и C», — теорема для всех пар подгрупп и в обе стороны. ' + N_REV });
  add({ theorem: 'Stab_Fix', file: GC, assumptions: CL, claim: C71A, note: '«Подгруппа восстанавливается по своему неподвижному полю»: ' + N_STAB });
  add({ theorem: 'v4_subgroups_exactly_five', file: GC, assumptions: CL, claim: C71B, note: DONE + ': фраза добавлена. ' + N_FIVE });
  add({ theorem: 'intermediate_classification', file: GC, assumptions: CL, claim: C71B, note: '«Всякое промежуточное поле … есть одно из пяти»: ' + N_INTER });
  renote(L('Это не «счётчиков поровну ($5=5$)», а сами отображения и сами подполя;'), null,
    { note: 'Отсылка к главе 11.1. С шага 1 Части XI: degree_and_galois_order_Q23 (algebra/FieldQ23.v:568) — базис из четырёх элементов, поле, четыре попарно различные симметрии и других нет; равенство degree_equals_galois_order (GaloisDegreeQ23.v:65) — равенство двух постоянных.' });

  // --- стр. 86–98: S3, S5, A5
  renote('Группа $S_3$ предъявлена конкретно', 's3_non_commutative',
    { note: 'Perm := nat -> nat (:29); шесть названных перестановок (:45–52); s3_non_commutative (:105): значения двух произведений в точке 1 различны. С шага 6 Части XI: ' + N_S3 });
  renote('Для *общей квинтики* (уравнения 5-й степени) группа Галуа', 'a5_is_simple',
    { note: 'Классическое утверждение; в названном файле — три постоянные (s5_order := 120, a5_order := 60, a5_normal_subgroup_count := 2), сноска 7 называет их числовым маркером. С шага 6 Части XI группы построены: ' + N_CARD + ' Неабелевость A₅ — A5_nonabelian (PermutationGroups.v:481). ' + N_CLASSIC });

  // --- стр. 104–119: производный ряд, движок
  renote('ToS формализует разрешимость *по-настоящему*', 'SolvableFrom',
    { note: 'Inductive SolvableFrom (:138): подгруппа тривиальна либо её производная подгруппа (IsDerived, :119) разрешима; Solvable := SolvableFrom fullS (:142). Что производная подгруппа есть у всякой подгруппы: derived_exists (algebra/PermutationGroups.v:155). Closed under the global context.' });
  renote('Группа *разрешима*, если этот ряд достигает тривиальной', 'Perfect',
    { note: 'Perfect := IsDerived fullS fullS (:225). «Никогда не дойдёт» верно для нетривиальной группы (условие названо в следующей фразе страницы); ' + N_TRIV });

  // --- стр. 121–132 (вопрос 1 — вариант 1): квинтика
  add({ theorem: 'A5_perfect', file: PG, assumptions: CL, claim: C121A,
    note: DONE + ' (вопрос 1 — вариант 1): абзац переписан. ' + N_A5P + ' ' + N_CARD });
  fix('Тогда движок даёт: $A_5$ (и содержащая её $S_5$) не разрешима', null,
    { claim: C121B, theorem: 'S5_not_solvable', file: PG, assumptions: CL,
      note: DONE + ' (вопрос 1 — вариант 1). ' + N_S5NS + ' ' + N_S5D });
  add({ theorem: 'A5_not_solvable', file: PG, assumptions: CL, claim: C121B, note: N_A5NS });
  add({ theorem: null, file: null, claim: C121C, note: DONE + ' (вопрос 1 — вариант 1): граница названа. Верно. ' + N_CLASSIC });
  fix('*простота $A_5$* — тяжёлая конечная комбинаторика на 60 элементах', null,
    { claim: C126A, theorem: 'A5_perfect', file: PG, assumptions: CL,
      note: DONE + ' (вопрос 1 — вариант 1): «подаётся как явная посылка, а не выводится» → «проверена перебором». ' + N_A5P + ' Простоты A₅ (перебора нормальных подгрупп) в src нет.' });
  fix('Это *посылка, а не аксиома*: файл остаётся *0 аксиом*', null,
    { claim: C126B, theorem: 'A5_not_solvable', file: PG, assumptions: CL,
      note: DONE + ' (вопрос 1 — вариант 1). ' + N_A5NS + ' Цена верна: Print Assumptions всех 85 объявлений PermutationGroups.v — Closed under the global context (_p11step6/VerifyStep6.v).' });
  add({ theorem: 'S5_not_solvable', file: PG, assumptions: CL, claim: C126B, note: N_S5NS });
  add({ theorem: null, file: null, claim: C126C, note: DONE + ' (вопрос 1 — вариант 1): граница названа. Верно. ' + N_CLASSIC });

  // --- стр. 134–138 (вопрос 2 — вариант 1): курсивная строка раздела
  fix('Теорема (0 аксиом): совершенная неабелева/нетривиальная не разрешима. Применение', 'perfect_nonabelian_not_solvable',
    { claim: C135, theorem: 'perfect_nonabelian_not_solvable_nodec', file: PG, assumptions: CL,
      note: DONE + ' (вопрос 2 — вариант 1). «Нетривиальная» — perfect_nontrivial_not_solvable (SolvableGroup.v:216); «неабелева» — ' + N_NODEC });
  add({ theorem: 'S5_derived_is_A5', file: PG, assumptions: CL, claim: C135, note: '«A₅ — коммутант S₅ (доказано перебором)»: ' + N_S5D });
  add({ theorem: 'S5_not_solvable', file: PG, assumptions: CL, claim: C135, note: N_S5NS });

  // --- «Корректность», «Что даёт», «Честные границы», итоги
  fix('**Корректность.** Соответствие корректно', null,
    { claim: C150, theorem: 'galois_inclusion_reversing', file: GC, assumptions: CL,
      note: DONE + ': «(на конкретном звене)» → «(для всех пар подгрупп, в обе стороны)». ' + N_REV + ' Гомоморфность и неподвижность на ℚ — sig_add … st_mul, base_fixed_by_all (GaloisQ23.v), act_endo (GaloisCorrespondenceQ23.v:117). «Совершенство даёт» — при нетривиальности (perfect_nontrivial_not_solvable, SolvableGroup.v:216).' });
  add({ theorem: 'galois_correspondence_Q23', file: GC, assumptions: CL, claim: C155A, note: DONE + ': фраза дополнена. ' + N_SYN });
  fix('Конкретную некоммутативную $S_3$ и числовой слой $S_5$', null,
    { claim: C155B, theorem: 'S5_has_120_elements', file: PG, assumptions: CL,
      note: DONE + ': «числовой слой S₅» → группы целиком. ' + N_CARD + ' S₃: ' + N_S3 });
  add({ theorem: 'A5_has_60_elements', file: PG, assumptions: CL, claim: C155B, note: N_CARD });
  add({ theorem: 'perfect_nonabelian_not_solvable_nodec', file: PG, assumptions: CL, claim: C155C, note: N_NODEC + ' «Абелева ⇒ разрешима» — abelian_solvable (SolvableGroup.v:147).' });
  add({ theorem: 'A5_perfect', file: PG, assumptions: CL, claim: C155C, note: N_A5P });
  add({ theorem: 'S5_not_solvable', file: PG, assumptions: CL, claim: C155C, note: N_S5NS });
  add({ theorem: null, file: null, claim: C155D, note: DONE + ': фраза уточнена. Верно. ' + N_CLASSIC });
  fix(L('*(а)* Соответствие построено для *конкретного* $ℚ[¤sqrt2,¤sqrt3]$ (явная таблица'), null,
    { claim: C165, theorem: 'galois_correspondence_Q23', file: GC, assumptions: CL,
      note: DONE + ': «без объекта-биекции и без классификации всех автоморфизмов» → что доказано. ' + N_SYN + ' Основной теоремы теории Галуа для произвольного расширения в src нет.' });
  add({ theorem: 'intermediate_classification', file: GC, assumptions: CL, claim: C165, note: '«Полнота списка промежуточных полей … при посылке»: ' + N_INTER });
  fix('*(б)* Движок неразрешимости полон (совершенная$', null,
    { claim: C168, theorem: 'A5_perfect', file: PG, assumptions: CL,
      note: DONE + ': добавлено «нетривиальная»; «простота A₅ принята посылкой» → «совершенность доказана перебором». ' + N_A5P + ' Простоты A₅ в src нет.' });
  add({ theorem: 'S5_not_solvable', file: PG, assumptions: CL, claim: C168, note: N_S5NS });
  fix('неразрешимость — совершенное ядро (движок, 0 аксиом, при посылке', null,
    { claim: C176, theorem: 'A5_perfect', file: PG, assumptions: CL, note: DONE + ' (вопрос 2 — вариант 1). ' + N_A5P });
  fix(L('*Соответствие Галуа* для $ℚ[¤sqrt2,¤sqrt3]$ — не совпадение счётчиков'), null,
    { claim: C181, theorem: 'galois_correspondence_Q23', file: GC, assumptions: CL,
      note: DONE + ': «полная биекция — математическое чтение» → «таблица доказана в обе стороны». ' + N_SYN });
  fix('*Неразрешимость квинтики* — не флаг, а движок', null,
    { claim: C184, theorem: 'quintic_group_engine', file: PG, assumptions: CL,
      note: DONE + ': «при явных посылках о A₅» → «доказаны». ' + N_ENG + ' ' + N_CLASSIC });

  // --- сноска 1
  add({ theorem: null, file: GC, claim: F1B,
    note: DONE + ': сноска дополнена. Цена верна: Print Assumptions всех 70 объявлений GaloisCorrespondenceQ23.v и всех 85 объявлений PermutationGroups.v — Closed under the global context (_p11step6/VerifyStep6.v).' });

  // --- сноска 2
  fix('Файл проверяет их действие, гомоморфность', 'sig_add', { claim: F2 });
  fix('Файл проверяет их действие, гомоморфность', 'sig_mul',
    { claim: F2, note: 'sig_mul (:81): Eeq (a_sig (Emul u v)) (Emul (a_sig u) (a_sig v)); так же tau_mul (:84), st_mul (:87).' });
  fix('Файл проверяет их действие, гомоморфность', 'base_fixed_by_all', { claim: F2 });
  add({ theorem: 'galois_group_exactly_four', file: FQ, assumptions: CL, claim: F2, note: DONE + ': «в файле не доказывается (математическое чтение)» → теорема. ' + N_EX4 });

  // --- сноска 3
  add({ theorem: 'V4_table', file: FQ, assumptions: CL, claim: F3B,
    note: DONE + ': сноска дополнена. V4_table (FieldQ23.v:552): девять равенств — три инволюции и шесть произведений σ, τ, στ. Closed under the global context.' });
  add({ theorem: 'v4_group_laws', file: GC, assumptions: CL, claim: F3B,
    note: 'v4_group_laws (GaloisCorrespondenceQ23.v:99): ассоциативность v4_mul, единица слева и справа, g·g = e, коммутативность. Closed under the global context.' });
  add({ theorem: 'act_mul', file: GC, assumptions: CL, claim: F3B,
    note: 'act_mul (GaloisCorrespondenceQ23.v:111): forall g h u, Eeq (act (v4_mul g h) u) (act g (act h u)). Closed under the global context.' });

  // --- сноска 5 (место 5.1)
  fix('`correspondence_inclusion_reversing` (`GaloisQ23.v`) — одно конкретное включение', 'correspondence_inclusion_reversing',
    { claim: F5I, assumptions: CL, note: DONE + ': названа как прежняя. ' + N_OLDINC });
  add({ theorem: 'galois_group_is_V4', file: GC, assumptions: CL, claim: F5A, note: DONE + ': сноска переписана. ' + N_V4 });
  add({ theorem: 'v4_subgroups_exactly_five', file: GC, assumptions: CL, claim: F5B, note: N_FIVE });
  add({ theorem: 'Fix_is_subfield', file: GC, assumptions: CL, claim: F5C, note: N_SUBF });
  add({ theorem: 'Stab_Fix', file: GC, assumptions: CL, claim: F5D, note: N_STAB });
  add({ theorem: 'galois_inclusion_reversing', file: GC, assumptions: CL, claim: F5E, note: N_REV });
  add({ theorem: 'galois_links_strict', file: GC, assumptions: CL, claim: F5E, note: N_STRICT });
  add({ theorem: 'intermediate_classification', file: GC, assumptions: CL, claim: F5F, note: N_INTER });
  add({ theorem: 'galois_correspondence_Q23', file: GC, assumptions: CL, claim: F5G, note: N_SYN });
  add({ theorem: null, file: GC, claim: F5H,
    note: 'Верно: в доказательстве используются разрешимость равенства рациональных чисел (Qeq_dec) и три посылки о корнях; Print Assumptions intermediate_classification — Closed under the global context (classic не используется). Без посылок разбор случаев «лежит — не лежит» для произвольного свойства K потребовал бы закона исключённого третьего.' });

  // --- сноска 6 (место 5.2)
  for (const th of ['perm_compose', 'transpose', 's3_non_commutative', 's3_12_23_at_1', 's3_23_12_at_1'])
    fix('`GaloisGroup.v`: `perm_compose`, `transpose`,', th, { claim: F6A });
  fix('`GaloisGroup.v`: `perm_compose`, `transpose`,', 's3_order',
    { claim: F6A,
      note: DONE + ': число привязано к списку. Definition s3_order : nat := 6 (GaloisGroup.v:128); s3_order_is_length (algebra/PermutationGroups.v:126): GaloisGroup.s3_order = length s3_all.' });
  for (const th of ['s3_six_distinct', 's3_arrangements_complete', 's3_closed', 's3_order_is_length'])
    add({ theorem: th, file: PG, assumptions: CL, claim: F6B, note: (th === 's3_six_distinct' ? DONE + ': сноска дополнена. ' : '') + N_S3 });

  // --- сноска 7
  add({ theorem: 'S5', file: PG, assumptions: CL, claim: F7B,
    note: DONE + ': сноска дополнена. Definition S5 : GroupStr := PG isperm eq_refl S5_cl S5_inv (PermutationGroups.v:411) — все перестановки пяти точек. ' + N_CARD });
  add({ theorem: 'A5', file: PG, assumptions: CL, claim: F7B,
    note: 'Definition A5 : GroupStr := PG evenperm eq_refl A5_cl A5_inv (PermutationGroups.v:421) — чётные перестановки (чётное число инверсий). ' + N_CARD });
  add({ theorem: 'S5_has_120_elements', file: PG, assumptions: CL, claim: F7B, note: N_CARD });
  add({ theorem: 'A5_has_60_elements', file: PG, assumptions: CL, claim: F7B, note: N_CARD });
  add({ theorem: 'GroupStr', file: SG, assumptions: CL, claim: F7B,
    note: 'Record GroupStr (SolvableGroup.v:40): носитель gT, операции gop, gid, ginv и пять полей-законов с равенством Лейбница.' });
  add({ theorem: null, file: PG, claim: F7C,
    note: 'Верно: понятия нормальной подгруппы и простой группы в src/algebra нет; доказана совершенность (A5_perfect, :460).' });

  // --- сноска 11 (место 5.3)
  fix('Формальный `quintic_galois_group_not_solvable` (`SolvableGroup.v`) доказывает именно движок', 'quintic_galois_group_not_solvable',
    { claim: F11A, assumptions: CL,
      note: DONE + ': названа как прежняя, с её лишней посылкой. Theorem quintic_galois_group_not_solvable (SolvableGroup.v:258): forall Quintic : GroupStr, (forall a b : gT Quintic, a = b \\/ a <> b) -> Perfect Quintic -> NonAbelianFull Quintic -> ~ Solvable Quintic. К S₅ она неприменима: S5_not_perfect (PermutationGroups.v:564). Closed under the global context.' });
  add({ theorem: 'perfect_nonabelian_not_solvable_nodec', file: PG, assumptions: CL, claim: F11A, note: DONE + ': сноска переписана. ' + N_NODEC });
  add({ theorem: 'A5_perfect', file: PG, assumptions: CL, claim: F11B, note: N_A5P });
  add({ theorem: 'A5_not_solvable', file: PG, assumptions: CL, claim: F11B, note: N_A5NS });
  add({ theorem: 'S5_derived_is_A5', file: PG, assumptions: CL, claim: F11B, note: N_S5D });
  add({ theorem: 'S5_not_solvable', file: PG, assumptions: CL, claim: F11B, note: N_S5NS });
  add({ theorem: 'derived_perfect_not_solvable', file: PG, assumptions: CL, claim: F11B, note: N_DPNS });
  add({ theorem: 'quintic_group_engine', file: PG, assumptions: CL, claim: F11B, note: N_ENG });
  fix('Связки «$A_5$ совершенна», «$A_5$ — коммутант $S_5$»', null,
    { claim: F11C, note: DONE + ': две связки из трёх стали теоремами (A5_perfect, S5_derived_is_A5); третья и равносильность с радикалами названы классическим чтением. Верно. ' + N_CLASSIC });

  // --- сноска 8: существование производной подгруппы
  renote('`algebra/SolvableGroup.v` (0 аксиом): абстрактная группа `GroupStr`', 'IsDerived',
    { note: 'IsDerived H D (:119): D лежит в H, содержит все коммутаторы элементов H и лежит во всякой подгруппе, их содержащей. Единственность — derived_unique (:156); существование — derived_exists (algebra/PermutationGroups.v:155).' });

  save();
}

// ================================================================ глава XI.6 (места 6.4, 6.6)
{
  const { fix, renote, add, save } = open('part11-ch06');
  const C92A = on6(L('$S_3$, группы $S_5$ и $A_5$ (совершенность $A_5$, неразрешимость $S_5$)'));
  const C93 = on6(L('абстрактное соответствие $L/K¤mapsto¤Aut(L/K)$ для *произвольного* $L/K$; простота $A_5$ (перебор нормальных подгрупп; движку достаточно доказанной совершенности); полная теорема Абеля–Руффини; Основная теорема теории Галуа в общем; общий закон башни'));
  const C153 = on6(L('движок групповой неразрешимости (совершенная неабелева$ ¤Rightarrow$ не разрешима; $A_5$ совершенна, $S_5$ не разрешима; к общей квинтике это прилагается классическим чтением)'));

  // стр. 31, 38, 152 (место 6.4)
  fix('*группа Галуа* — роль-симметрия корней (конкретная $V_4$-таблица', 'correspondence_inclusion_reversing',
    { theorem: 'galois_inclusion_reversing', file: GC, assumptions: CL,
      note: KEPT + '«обращение включения» — ' + N_REV + ' Автоморфизмы — galois_group_is_V4 (:134); неподвижные подполя — Fix_is_subfield (:425).' });
  fix('с настоящим соответствием (для', 'fix_V4_iff',
    { theorem: 'galois_correspondence_Q23', file: GC, assumptions: CL, note: KEPT + N_SYN });
  fix('В центре — конкретная $V_4$-таблица Галуа для', 'correspondence_inclusion_reversing',
    { theorem: 'galois_inclusion_reversing', file: GC, assumptions: CL, note: KEPT + N_REV + ' Свод — galois_correspondence_Q23 (:746).' });
  renote(L('соответствие Галуа (подгруппа${}¤leftrightarrow{}$подполе)'), 'fix_tau_iff',
    { note: 'Названо как правило теории. В src ему отвечают леммы о неподвижных множествах (fix_sig_iff, fix_tau_iff, fix_st_iff, fix_V4_iff) и, с шага 6 Части XI, соответствие в обе стороны для этого расширения: galois_correspondence_Q23 (algebra/GaloisCorrespondenceQ23.v:746). Closed under the global context.' });

  // стр. 92: строка «Построено»
  fix(L('$S_3$ и числовой слой $S_5$'), 's3_non_commutative',
    { claim: C92A,
      note: DONE + ': «числовой слой S₅» → группы целиком. S₃: s3_non_commutative (GaloisGroup.v:105) и ' + N_S3 + ' S₅ и A₅ — отдельные записи к той же фразе.' });
  add({ theorem: 'A5_perfect', file: PG, assumptions: CL, claim: C92A, note: '«Совершенность A₅»: ' + N_A5P + ' ' + N_CARD });
  add({ theorem: 'S5_not_solvable', file: PG, assumptions: CL, claim: C92A, note: '«Неразрешимость S₅»: ' + N_S5NS });
  fix(L('движок разрешимости (совершенная неабелева$ ¤Rightarrow$ не разрешима)'), 'perfect_nonabelian_not_solvable',
    { theorem: 'perfect_nonabelian_not_solvable_nodec', file: PG, assumptions: CL,
      note: KEPT + 'в прежней теореме стояла третья, не названная посылка; теперь — ' + N_NODEC });

  // стр. 93: строка «Труд-бэклог»
  fix(L('абстрактное соответствие $L/K¤mapsto¤Aut(L/K)$ для *произвольного* $L/K$; простота $A_5$ *внутри* движка'), 'a5_is_simple',
    { claim: C93, theorem: null, file: null, assumptions: undefined,
      note: DONE + ': слова о простоте A₅ уточнены. Статус «не сделано» честен: простоты A₅ в src нет (a5_is_simple, GaloisCorrespondence.v:142, — равенство постоянной числу); совершенность доказана — A5_perfect (PermutationGroups.v:460). Основной теоремы теории Галуа в общем виде и общего закона башни в src нет; для ℚ ⊂ ℚ[√2] ⊂ ℚ[√2,√3] — tower_law_Q23 (FieldQ23.v:398), galois_correspondence_Q23 (GaloisCorrespondenceQ23.v:746). ' + N_CLASSIC });

  // стр. 129 — смешанная: движок закрыт, «замыкание как процесс» остаётся до шага 7
  fix(L('движок неразрешимости (совершенная неабелева$ ¤Rightarrow$ не разрешима), и замыкание как процесс.'), 'quintic_galois_group_not_solvable',
    { verdict: 'mismatch-statement', theorem: 'perfect_nonabelian_not_solvable_nodec', file: PG, assumptions: CL,
      note: 'Движок закрыт на шаге 6 Части XI (01.12): ' + N_NODEC + ' Остаётся «замыкание как процесс» — запись AlgTower без полей и корней (заметки, расхождение 1; шаг 7). Цена верна.' });

  // стр. 153: итог Части
  fix('движок групповой неразрешимости (совершенная неабелева$', 'quintic_galois_group_not_solvable',
    { claim: C153, theorem: 'quintic_group_engine', file: PG, assumptions: CL,
      note: DONE + ': «с явными классическими посылками о A₅/S₅» → что доказано и что остаётся чтением. ' + N_ENG + ' ' + N_CLASSIC });

  save();
}
