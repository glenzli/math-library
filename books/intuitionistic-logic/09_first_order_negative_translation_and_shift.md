# 第九章　量词为什么要在翻译时分别处理

在命题逻辑中，第八章已经把整个负翻译化成了最外面两道否定。现在看一句“每个对象都有某个性质或没有该性质”。经典证明可以对任意对象使用排中律，然后取全称；如果来到信息不断增长的世界，某一个对象迟早能判定，并不意味着会等到一个时刻，让所有对象同时完成判定。全称的这种要求，是把上一章的外层做法直接搬过来时真正遇到的障碍。

## 9.1 两个量词的翻译与鲜变量

沿用第六章无等号、无函数和个体常项的关系语言。$\vdash_{\mathrm I}$ 现在包含第六章的四条量词规则；$\vdash_{\mathrm C}$ 在此基础上加全体公式的双重否定消去。命题联结词、原子与 $\bot$ 的翻译不变，在它们上面加两条：
$$
(\forall x\,A)^{\mathsf N}=\forall x\,A^{\mathsf N},\qquad
(\exists x\,A)^{\mathsf N}=\neg\neg\exists x\,A^{\mathsf N}. \tag{9.1}
$$
全称保留在原来的位置，存在的外面加双重否定；二者在构造上并不对称。

翻译不会改动原子式的项、量词的绑定位置或自由变量集合。并且它与避捕获代换可交换：
$$
\bigl(A[y/x]\bigr)^{\mathsf N} \quad\text{与}\quad
A^{\mathsf N}[y/x]
$$
仅可能差束缚变量的改名。这可按语法结构检查：对原子是同一代换，对联结词分别进入子式，新增的否定不引入变量。在量词 $Qz$ 处，若 $z=x$ 则代换不进入其管辖范围；若须重命名，任选不在原式和代入项中出现的变量，翻译后仍然鲜，然后在子式上继续。因而复制量词推导时不能忽略鲜变量的条件，但也不需要另造一套条件。

**定理 9.1（一阶负翻译）。** 对第六章的一阶语言，所有 $A^{\mathsf N}$ 均直觉主义稳定，而且
$$
\Gamma\vdash_{\mathrm C} A\quad\Longrightarrow\quad
\Gamma^{\mathsf N}\vdash_{\mathrm I} A^{\mathsf N}.
$$
在经典系统中，$A^{\mathsf N}$ 与 $A$ 等价。

**证明。** 按公式归纳验证稳定。第八章已处理命题成分；存在译式是否定公式，已知稳定。若每个 $A^{\mathsf N}$ 的实例稳定，给定 $\neg\neg\forall x A^{\mathsf N}$，用鲜变量 $y$ 的消去实例 $(\forall x A^{\mathsf N})\to A^{\mathsf N}[y/x]$，配上双重否定的提升引理，得到 $\neg\neg A^{\mathsf N}[y/x]$，再用实例稳定性。$y$ 可以取到不在未解除假设中自由出现，故能作全称引入（再把束缚字母换回 $x$）。此处先得到逐实例的双重否定，然后借实例已经稳定来消去，并没有从逐实例双重否定直接推出全称式的双重否定。

再按经典推导的树高归纳。所有命题规则由第八章的论证重接；全称引入的鲜变量条件由翻译保持自由变量保证，全称消去由代换可交换保证。存在引入先按翻译后的实例得 $\exists xA^{\mathsf N}$，再加双重否定。对存在消去，归纳给出主支 $\neg\neg\exists x A^{\mathsf N}$ 与在暂许 $A^{\mathsf N}[y/x]$ 下推出 $C^{\mathsf N}$ 的见证分支。暂设普通的 $\exists x A^{\mathsf N}$，用这个分支作直觉主义存在消去，得 $C^{\mathsf N}$。解除暂设，提升到双重否定中，再以 $C^{\mathsf N}$ 的稳定性消去，得到译后的结论。见证变量 $y$ 对原有上下文和结论都是鲜的，翻译后也保持鲜，临时见证没有留在结论里。经典双重否定消去仍用译式稳定性处理。

经典等价性也按公式结构列出两向推导。除已有的命题步骤外，量词体的两向转换对任意鲜变量实例都成立：全称通过实例后重新全称化，存在通过鲜变量消去后用另一量词体重新引入。经典还能消去存在译式外的双重否定，因此得到两向等价。证毕。

## 9.2 一个最外层的双重否定不能替代 (9.1)

取闭公式 $E=\forall x(P(x)\vee\neg P(x))$。它经典可证：对自由变量得到排中式，再作全称引入。本章的第七章例题 7.4 已经提供一个反模型：世界按 $n\in\mathbb N$ 排成链，论域固定为 $\mathbb N$，$P_n=\{0,\ldots,n-1\}$。在每个 $n$，对象 $n$ 还不满足 $P$，且在下一世界会满足 $P$，所以当时也不迫真 $\neg P(n)$。根本没有一个世界迫真 $E$，从而任一点都迫真 $\neg E$，也都不迫真 $\neg\neg E$。由第六章的可靠性，$\neg\neg E$ 不可在纯直觉主义一阶系统中证明。这正是一阶 Glivenko 写法的失败，不是负翻译定理的失败。

真实译式是 $\forall x\,\neg\neg(\neg\neg P(x)\vee\neg\neg\neg P(x))$。对任一公式 $D$，$\neg\neg(D\vee\neg D)$ 可直接用直觉主义规则证明：假设 $\neg(D\vee\neg D)$，从暂设 $D$ 可导矛盾，故得 $\neg D$；它却又能放进析取的另一支，再次矛盾。取 $D=\neg\neg P(x)$ 并全称化，就得到译式。它允许逐对象的析取以带否定的形式出现，没有承诺把全部对象的原析取同时判定出来。

## 9.3 添上移位原则，能恢复什么

把第七章的模式 $\forall x\neg\neg B\to\neg\neg\forall x B$ 作为公理加入一阶直觉主义逻辑，记为 $\mathrm I+\mathrm{DNS}$。这里对所有公式 $B$ 加其模式实例，不暗示这些实例在任意扩域模型都有效。

**命题 9.2（加 DNS 后的外层双重否定）。** 在 $\mathrm I+\mathrm{DNS}$ 中，任何一阶公式 $A$ 的 $A^{\mathsf N}$ 与 $\neg\neg A$ 双向可推。因此 $\vdash_{\mathrm C}A$ 当且仅当 $\vdash_{\mathrm I+\mathrm{DNS}}\neg\neg A$。

**证明。** 按结构归纳。命题联结词用第八章命题 8.3 的那些双向推导。对 $\forall x B$，由归纳假设可把译式 $\forall x B^{\mathsf N}$ 换成 $\forall x\neg\neg B$：取一个鲜的实例，用点态等价转换，再全称化，反向同理。由 $\neg\neg\forall xB$ 可直接推出 $\forall x\neg\neg B$，因为全称消去能提升到双重否定下，再对鲜变量全称化；另一个方向就是 DNS。

对 $\exists x B$，译式按照归纳假设等价于 $\neg\neg\exists x\neg\neg B$，因为点态两向推导可经存在消去、引入后提升到双重否定里。由 $\exists x B$ 可得 $\exists x\neg\neg B$，故能从 $\neg\neg\exists x B$ 得到这条译式。反方向若暂设 $\neg\exists x B$，就得到 $\forall x\neg B$：任取鲜实例，若有 $B$ 即可引入存在而冲突。若还有 $\exists x\neg\neg B$，则用任一临时见证便有 $\neg B$ 与 $\neg\neg B$ 同时成立，因此 $\neg\exists x\neg\neg B$。这与 $\neg\neg\exists x\neg\neg B$ 冲突，解除假设得 $\neg\neg\exists x B$。存在这一步不需要 DNS。

最后经典可证推出译式直觉主义可证，再由刚证的等价得 $\mathrm I+\mathrm{DNS}$ 可证 $\neg\neg A$。反向，DNS 在经典逻辑中可证：对任意对象先消去实例的双重否定，再全称化并引入外层双重否定；所以扩充系统的证明仍是经典证明，最后消去 $\neg\neg A$ 即可。证毕。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1**　令 $A(x)=\exists y\bigl(R(x,y)\vee\forall z\,Q(y,z)\bigr)$。先把自由 $x$ 避捕获地代换成 $y$，再写出译式。比较先翻译再代换所得结果，指出最后哪些变量仍然自由。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2**　利用量词引入和消去，双向证明 $\neg\exists xC\leftrightarrow \forall x\neg C$。据此写出等价于 $(\exists x B)^{\mathsf N}$、外层没有存在量词的一个公式；不得使用 DNS。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3**　把 §9.2 的世界链改成论域 $D_n=\{0,\ldots,n\}$、$P_n=\{0,\ldots,n-1\}$。证明同一个 $E$ 的 $\neg\neg E$ 仍然在根不迫真，并说明这个模型为何不能用“每点对象有限”来得到反方向。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4**　写出经典可证公式 $\neg\forall xP(x)\to\exists x\neg P(x)$ 的负翻译，并直接证明译式（不调用定理 9.1）。提示：在否定存在的假设下，先对鲜变量获得一个四重否定的原子实例。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5**　记 $B(x)=(P(x)\to Q(x))\vee\exists yR(x,y)$。对 $F=\forall xB(x)$，写出 $F^{\mathsf N}$，并说明为了把 $F^{\mathsf N}$ 与 $\neg\neg F$ 双向互推，命题 9.2 的证明在此只需要哪一个 DNS 实例，而不是为每个子式添加一个 DNS 模式。

</div>
