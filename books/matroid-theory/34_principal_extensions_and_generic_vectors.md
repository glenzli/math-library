# 第三十四章　给一个闭集添入一般位置的元素

已有一批向量时，想在其中某个平面里再放一根向量，往往会刻意避开已画出的几条直线。这样新向量仍落在平面里，却不会早早被某条旧直线张成。用拟阵语言说，就是指定一个闭集作为新元素的最小旧支撑，然后只保留这种支撑强制的相依。困难在于：即使当前拟阵没有向量表示，这种加法也必须通过秩公理。

## 34.1 新元素在什么时候增加一份秩

设 $M$ 是有限地集 $E$ 上的拟阵，秩函数为 $r$，取一个闭集 $F\subseteq E$ 与一个新标签 $e\notin E$。沿用[第七章](07_characteristic_polynomial_and_broken_circuits.md)的闭包 $\operatorname{cl}(S)=\{x:r(S\cup\{x\})=r(S)\}$。定义

$$
\delta(S)=
\begin{cases}
0,&F\subseteq\operatorname{cl}(S),\\
1,&F\not\subseteq\operatorname{cl}(S)
\end{cases}
\qquad(S\subseteq E).
$$

令新秩在不含 $e$ 的集合上不变，在含 $e$ 的集合上取

$$
r'(S\cup\{e\})=r(S)+\delta(S)=\min\{r(S)+1,\ r(S\cup F)\}.
$$

末一式成立，因为 $F\subseteq\operatorname{cl}(S)$ 恰等价于 $r(S\cup F)=r(S)$；不包含时，至少有一个元素带来一单位的秩。

**定理 34.1（主扩张的秩）。** 上述 $r'$ 是 $E\cup\{e\}$ 上的一个拟阵秩，删去 $e$ 后恢复 $M$。并且它是唯一满足下列条件的单元素扩张：对每个 $S\subseteq E$，新元素 $e$ 在新拟阵的 $S$ 闭包中，当且仅当 $F\subseteq\operatorname{cl}_M(S)$。记该拟阵为 $M+_F e$。

**证明。** 用[第四章](04_matroid_contraction_rank.md)引理 4.0 的秩公理。整数性与界 $0\le r'(X)\le |X|$ 由定义直接成立。对 $S\subseteq T\subseteq E$，闭包单调，故 $\delta(S)\ge\delta(T)$。若两值相等，则 $r'(S\cup\{e\})\le r'(T\cup\{e\})$ 来自原秩单调；若 $\delta$ 从一降为零，原秩必增加至少一。理由是：若 $r(S)=r(T)$，则 $T\subseteq\operatorname{cl}(S)$，所以两者闭包相同，不能使 $\delta$ 变化。若较小集合不含 $e$，单调性直接从原秩和 $\delta\ge0$ 得出。

次模性在两个集合都不含 $e$ 时沿用原秩；只有一个含 $e$ 时，附加项之差为 $\delta(S)-\delta(S\cup T)\ge0$，其中 $S$ 是含 $e$ 的那一方删去 $e$ 所得。两者均含 $e$ 时，附加项之差为

$$
\delta(S)+\delta(T)-\delta(S\cup T)-\delta(S\cap T).
$$

由 $\delta$ 的单调性和零一取值，唯一可能使此式为负的是 $\delta(S)=\delta(T)=0$、$\delta(S\cap T)=1$，此时差为 $-1$。若原秩的次模差是正整数，已经足以抵消。若原秩的次模差为零，取 $L=\operatorname{cl}(S)\cap\operatorname{cl}(T)$。对两个闭包使用次模性，且 $\operatorname{cl}(S)\cup\operatorname{cl}(T)$ 与 $S\cup T$ 同秩，得到

$$
r(L)\le r(S)+r(T)-r(S\cup T)=r(S\cap T).
$$

因为 $S\cap T\subseteq L$，两者同秩，故 $L\subseteq\operatorname{cl}(S\cap T)$。另一方面 $\delta(S)=\delta(T)=0$ 蕴含 $F\subseteq L$，所以 $\delta(S\cap T)=0$，矛盾。故 $r'$ 满足全部秩公理。

删去 $e$ 后的秩按定义未变。另一方面，任一单元素扩张中添 $e$ 的秩增量只能是零或一，等于零恰当且仅当 $e$ 在闭包中。题设的闭包判据因而唯一决定所有新秩。

要注意，$F$ 是旧拟阵的闭集，不是新闭集：在新拟阵里，$F$ 的闭包必包含 $e$。无论选哪个 $F$，新总秩都不增加，因为 $F\subseteq E=\operatorname{cl}_M(E)$。

## 34.2 向量表示里的一般位置

**命题 34.2。** 若 $M$ 可由无限域 $k$ 上的带标签向量 $(v_x)_{x\in E}$ 表示，且 $F$ 是其闭集，则 $M+_F e$ 可通过在同一向量空间添一个向量 $v_e$ 得到。

**证明。** 设 $W=\operatorname{span}\{v_x:x\in F\}$。对每个 $S$ 满足 $F\not\subseteq\operatorname{cl}_M(S)$，有 $W\not\subseteq U_S=\operatorname{span}\{v_x:x\in S\}$，所以 $W\cap U_S$ 是 $W$ 的真线性子空间。所有这些真子空间只有有限多个。若 $W=0$，不存在这样的 $S$，取 $v_e=0$。否则，在每个真子空间上选一个恒为零、但在 $W$ 上不恒为零的线性函数，可由延拓一组基构造。

这些函数的乘积是 $W$ 的坐标上的非零多项式。无限域上的非零多项式至少在一点非零：对变量数归纳，将多项式视为最后一个变量的多项式，先取其某个非零系数不消失的一组其他变量，再避开最后一个变量中有限多个根。故可在 $W$ 中选一点 $v_e$ 同时避开所有这些真子空间。若不存在待避开的真子空间，乘积取一，任选向量即可。

当 $F\subseteq\operatorname{cl}_M(S)$ 时，$W\subseteq U_S$，故 $v_e$ 已在 $U_S$ 中；其余情形离开。于是添列后的秩增量正是上述 $\delta(S)$，由唯一性得到主扩张。

例如只给三维空间的三个标准基向量 $a,b,c$，取旧闭集 $F=\{a,b\}$。添 $a+b$ 作为 $e$，在 $a,b$ 平面里，但既不是 $a$ 的倍数，也不是 $b$ 的倍数。新出现的最小依赖为 $\{a,b,e\}$；含 $c$ 的集合不会因此压掉独立的第三方向。与其说要选一个「随机」向量，不如说必须排除具体几种会额外产生相依的子空间。

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1** 说明当 $F$ 的秩为零时，新元素是环元；若 $F$ 的秩为一且 $a\in F$ 不是环元，则 $e$ 与 $a$ 平行。核对这里没有增加总秩。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2** 取标准基 $a,b,c$ 与闭集 $F=\{a,b\}$。用主扩张秩式而不只用坐标检查：哪些含 $e$ 的二元集独立？含 $e$ 的三元集有几个独立？列出全部回路。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3** 在 $\mathbb F_2^2$ 里用三个非零向量表示 $U_{2,3}$。对整块 $F=E$ 作主扩张，证明得到 $U_{2,4}$，但新拟阵不能仍由 $\mathbb F_2$ 上的向量表示。

</div>

<div data-mb-exercise="ch34-ex04">

**34.4** 设 $M$ 已在有限域 $\mathbb F_q$ 上给出向量表示，$W=\operatorname{span}F$ 有维数 $d\ge1$。若命题 34.2 中需避开的不同真子空间数为 $b$，证明当 $q>b$ 时仍能在 $W$ 内添入所需向量。作为一个粗界，说明 $q>2^{|E|}$ 足够。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5** 对同一个 $M$ 与同一个新标签 $e$，设 $F,F'$ 都是闭集。证明 $M+_F e=M+_{F'}e$ 当且仅当 $F=F'$。

</div>
