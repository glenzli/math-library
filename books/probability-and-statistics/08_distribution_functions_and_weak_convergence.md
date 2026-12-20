# 第八章　分布函数与依分布收敛

用真值为 $0$ 的标准样品校准一台仪器。第 $n$ 次校准后，仪器总是报出 $1/n$。误差明明在缩小，但如果每次只问「读数是否不超过 $0$」，仪器读数给出的回答一直是「否」，真值给出的回答却是「是」。把门槛换成任意固定的正数，情况就不同了：校准做得足够多以后，读数和真值都会不超过门槛。门槛取负数时，两者又都超过门槛。

现在让读数随试验而变动。问「是否不超过门槛」，得到的就不再是一个固定的回答，而是一个概率。若要用这些门槛概率描述两组读数的分布越来越接近，应该在哪些门槛上比较它们？上面的例子说明，要求每道门槛上的概率都收敛，会把最简单的逼近也排除在外。

## 8.1 有限测度与分布函数

门槛升高时，被计入的结果只会增多。门槛从一侧逐步靠近一个数时，被计入的事件则形成一列嵌套的集合。要把事件的这些变化变成概率的变化，先要知道测度如何处理包含关系、递增的并集和递减的交集。

**定义 8.1（有限测度）**　设 $\mathcal A$ 是集合 $S$ 上的一个 $\sigma$-代数，即 $\mathcal A$ 包含 $S$，并且对补集和可数并封闭。集合函数 $\mu:\mathcal A\to[0,\infty]$ 若满足 $\mu(\varnothing)=0$，且对任意两两不交的 $A_1,A_2,\ldots\in\mathcal A$ 有
$$
\mu\left(\bigcup_{k\ge 1}A_k\right)=\sum_{k\ge 1}\mu(A_k),
$$
就称为测度。若 $\mu(S)<\infty$，就称为有限测度；若 $\mu(S)=1$，就称为概率测度。「有限」指总测度有限，不是指 $S$ 只有有限多个元素。

**命题 8.2（有限测度的基本性质）**　设 $\mu$ 是 $(S,\mathcal A)$ 上的有限测度。对任意 $A,B\in\mathcal A$，若 $A\subseteq B$，则 $\mu(B)=\mu(A)+\mu(B\setminus A)$，因而 $\mu(A)\le\mu(B)$。不论 $A,B$ 是否有包含关系，都有 $\mu(A\cup B)\le\mu(A)+\mu(B)$。此外，对任意可测集列 $(A_n)$：

- 若 $A_n\subseteq A_{n+1}$ 且 $A=\bigcup_{n\ge 1}A_n$，记作 $A_n\uparrow A$，则 $\mu(A_n)\to\mu(A)$。
- 若 $A_n\supseteq A_{n+1}$ 且 $A=\bigcap_{n\ge 1}A_n$，记作 $A_n\downarrow A$，则 $\mu(A_n)\to\mu(A)$。

**证明。** 在不交集合列的末尾补上空集，可由可数可加性得到有限可加性。若 $A\subseteq B$，把 $B$ 拆成不交的 $A$ 和 $B\setminus A$，便得到第一个等式；由测度非负可得单调性。把 $A\cup B$ 拆成不交的 $A$ 和 $B\setminus A$，再用 $\mu(B\setminus A)\le\mu(B)$，便得到并集的不等式。

若 $A_n\uparrow A$，令 $D_1=A_1$，并对 $k\ge 2$ 令 $D_k=A_k\setminus A_{k-1}$。每个 $D_k$ 都是第 $k$ 步新增的部分，因此各 $D_k$ 两两不交，前 $n$ 项的并是 $A_n$，全部的并是 $A$。由可加性，
$$
\mu(A_n)=\sum_{k=1}^n\mu(D_k)\longrightarrow
\sum_{k\ge 1}\mu(D_k)=\mu(A).
$$
若 $A_n\downarrow A$，则 $S\setminus A_n\uparrow S\setminus A$。应用刚证的结论，得到
$$
\mu(A_n)=\mu(S)-\mu(S\setminus A_n)
\longrightarrow \mu(S)-\mu(S\setminus A)=\mu(A).
$$
这一步用到了 $\mu(S)<\infty$，所以等式中的减法有意义。

**回顾 8.3（分布函数，见定义 6.4）**　对实值随机变量 $X$，记其分布函数为 $F_X:\mathbb R\to[0,1]$，即
$$
F_X(t)=\mathbb P(X\le t),\qquad t\in\mathbb R.
$$
这里 $\{X\le t\}$ 是 $(-\infty,t]$ 在 $X$ 下的原像，由 $X$ 的可测性知它是一个事件。定义不要求 $X$ 有密度，也不要求它只取可数多个值。

**命题 8.4（分布函数的基本性质）**　设 $X$ 是概率空间 $(\Omega,\mathcal F,\mathbb P)$ 上的实值随机变量。则 $F_X$ 非降，在每个实数处右连续，且
$$
\lim_{t\to-\infty}F_X(t)=0,\qquad
\lim_{t\to+\infty}F_X(t)=1.
$$
对每个 $t\in\mathbb R$，左极限 $F_X(t-)=\lim_{s\uparrow t}F_X(s)$ 存在，并且
$$
F_X(t-)=\mathbb P(X<t),\qquad
F_X(t)-F_X(t-)=\mathbb P(X=t).
$$
因此，$F_X$ 在 $t$ 处连续当且仅当 $\mathbb P(X=t)=0$。

**证明。** 若 $s\le t$，则 $\{X\le s\}\subseteq\{X\le t\}$。由命题 8.2 的单调性，$F_X(s)\le F_X(t)$。

固定 $t$。当正整数 $m$ 增大时，$\{X\le t+1/m\}\downarrow\{X\le t\}$。命题 8.2 的递减连续性给出 $F_X(t+1/m)\to F_X(t)$。对任意 $0<h\le 1/m$，由非降性有
$$
F_X(t)\le F_X(t+h)\le F_X(t+1/m).
$$
所以右极限确实等于 $F_X(t)$，不只是在所选的门槛序列上如此。

因为 $X$ 的每个取值都是实数（不是 $\pm\infty$），$\{X\le m\}\uparrow\Omega$，而 $\{X\le -m\}\downarrow\varnothing$。由命题 8.2 的两条连续性，$F_X(m)\to1$、$F_X(-m)\to0$。当 $t\ge m$ 时，$F_X(m)\le F_X(t)\le1$；当 $t\le -m$ 时，$0\le F_X(t)\le F_X(-m)$。这就给出了两个无穷端点的极限。

从左侧靠近时，$\{X\le t-1/m\}\uparrow\{X<t\}$，故 $F_X(t-1/m)\to\mathbb P(X<t)$。若 $t-1/m\le s<t$，由事件包含关系和命题 8.2，$F_X(t-1/m)\le F_X(s)\le\mathbb P(X<t)$，所以左极限就是 $\mathbb P(X<t)$。最后，$\{X\le t\}$ 是 $\{X<t\}$ 与 $\{X=t\}$ 的不交并，由可加性得到跳跃公式。右连续性已证，因此左极限等于函数值，正是 $F_X$ 在 $t$ 处连续的条件。

两侧极限的差别来自定义里的等号。从右侧降低门槛时，恰等于 $t$ 的结果始终计入；从左侧升高门槛时，它们始终还没有计入。同样，对 $a\le b$，从事件 $\{X\le b\}$ 中去掉 $\{X\le a\}$，命题 8.2 就给出 $\mathbb P(a<X\le b)=F_X(b)-F_X(a)$。

## 8.2 在连续点比较分布

如果极限分布在一个门槛上有跳跃，把读数向右挪一点，就可能把原先计在门槛以内的一整块概率移出去。挪动的距离可以很小，这块概率却不必小。连续点没有这个问题：从左右两侧靠近门槛，极限分布函数给出的是同一个数。

**定义 8.5（依分布收敛）**　设 $X_1,X_2,\ldots$ 和 $X$ 都是实值随机变量，它们可以定义在不同的概率空间上。若对 $F_X$ 的每个连续点 $t\in\mathbb R$ 都有
$$
\lim_{n\to\infty}F_{X_n}(t)=F_X(t),
$$
就称 $X_n$ 依分布收敛到 $X$，记作 $X_n\xrightarrow{\mathrm d}X$。每个分布函数都在相应随机变量自己的概率空间上计算。

**例 8.6（仪器读数的门槛）**　在任一概率空间上取常量随机变量 $X_n=1/n$ 和 $X=0$。判断 $X_n$ 是否依分布收敛到 $X$，并比较它们在门槛 $0$ 处的分布函数值。

**解。** $F_{X_n}(t)$ 在 $t<1/n$ 时为 $0$，在 $t\ge1/n$ 时为 $1$。$F_X(t)$ 在 $t<0$ 时为 $0$，在 $t\ge0$ 时为 $1$。若 $t<0$，两者都为 $0$；若 $t>0$，只要 $n$ 足够大，使 $1/n\le t$，两者便都为 $1$。这覆盖了 $F_X$ 的全部连续点，所以按定义 8.5，$X_n\xrightarrow{\mathrm d}X$。但 $F_{X_n}(0)=0$ 对每个 $n$ 都成立，而 $F_X(0)=1$。事实上，这列函数的逐点极限在 $0$ 处不右连续，按命题 8.4，它不是分布函数。

**例 8.7（均匀网格逼近均匀分布）**　对每个正整数 $n$，令 $V_n$ 在网格 $\{1/n,2/n,\ldots,n/n\}$ 的每个点各取概率 $1/n$。令 $U$ 服从 $[0,1]$ 上的均匀分布，即其密度在 $(0,1)$ 上等于 $1$，其余处等于 $0$。求这两个分布函数，判断 $V_n$ 是否依分布收敛到 $U$。

**解。** 当 $0\le t<1$ 时，网格点 $k/n$ 被计入恰好是因为 $k\le nt$。满足条件的正整数 $k$ 有 $\lfloor nt\rfloor$ 个，其中 $\lfloor x\rfloor$ 表示不超过 $x$ 的最大整数。门槛为负时没有网格点被计入，门槛达到 $1$ 时所有点都被计入。至于 $U$，前面关于密度的积分公式说，具有密度的随机变量落入一个区间的概率等于密度在该区间上的积分。这里 $F_U(t)$ 就是 $(0,1)$ 与 $(-\infty,t]$ 的交的长度。因此
$$
F_{V_n}(t)=
\begin{cases}
0,&t<0,\\
\lfloor nt\rfloor/n,&0\le t<1,\\
1,&t\ge 1,
\end{cases}
\qquad
F_U(t)=
\begin{cases}
0,&t<0,\\
t,&0\le t<1,\\
1,&t\ge 1.
\end{cases}
$$
当 $0\le t<1$ 时，$0\le nt-\lfloor nt\rfloor<1$；在其余门槛上，两个函数值相同。故对每个实数 $t$，都有 $0\le F_U(t)-F_{V_n}(t)<1/n$。由于 $F_U$ 处处连续，由定义 8.5 得 $V_n\xrightarrow{\mathrm d}U$。每个 $V_n$ 都只有有限多个可能值，极限分布却有密度。

## 8.3 小误差怎样控制门槛概率

在均匀网格的例子中，我们没有规定 $V_n$ 与 $U$ 怎样在同一次试验中出现，也不需要这样做。若两个量确实来自同一次试验，还可以问一个更细的问题：在同一个样本点上，它们的取值相差多少？

**定义 8.8（依概率收敛）**　设 $X_1,X_2,\ldots$ 和 $X$ 是同一概率空间 $(\Omega,\mathcal F,\mathbb P)$ 上的实值随机变量。若对每个 $\varepsilon>0$ 都有
$$
\mathbb P(|X_n-X|>\varepsilon)\longrightarrow 0,
$$
就称 $X_n$ 依概率收敛到 $X$，记作 $X_n\xrightarrow{\mathbb P}X$。

前面的弱大数定律给过一个实例：若同一概率空间上的实值随机变量 $Z_1,Z_2,\ldots$ 独立同分布，且 $\mathbb E[Z_1^2]<\infty$，则样本平均数依概率收敛到常数 $\mathbb E[Z_1]$。下面不限定随机变量来自样本平均，也不要求极限是常数。

即使两个读数相差不大，只要它们靠近门槛，就仍然可能落在门槛的两侧。为了控制这种情况，可以把门槛分别向左和向右让出一点，再单独处理误差太大的情形。

**命题 8.9（依概率收敛推出依分布收敛）**　设 $X_1,X_2,\ldots$ 和 $X$ 是同一概率空间 $(\Omega,\mathcal F,\mathbb P)$ 上的实值随机变量。若 $X_n\xrightarrow{\mathbb P}X$，则 $X_n\xrightarrow{\mathrm d}X$。

**证明。** 固定 $F_X$ 的一个连续点 $t$，并任取 $\varepsilon>0$。令 $E_n=\{|X_n-X|>\varepsilon\}$。在 $E_n$ 之外，若 $X\le t-\varepsilon$，则 $X_n\le X+\varepsilon\le t$；若 $X_n\le t$，则 $X\le X_n+\varepsilon\le t+\varepsilon$。因此
$$
\{X\le t-\varepsilon\}\subseteq\{X_n\le t\}\cup E_n,\qquad
\{X_n\le t\}\subseteq\{X\le t+\varepsilon\}\cup E_n.
$$
由命题 8.2 的单调性和并集不等式，
$$
F_X(t-\varepsilon)-\mathbb P(E_n)
\le F_{X_n}(t)
\le F_X(t+\varepsilon)+\mathbb P(E_n).
$$
对固定的 $\varepsilon$，定义 8.8 给出 $\mathbb P(E_n)\to0$。于是
$$
F_X(t-\varepsilon)\le
\liminf_{n\to\infty}F_{X_n}(t)
\le \limsup_{n\to\infty}F_{X_n}(t)
\le F_X(t+\varepsilon).
$$
现在令 $\varepsilon\downarrow0$。因为 $F_X$ 在 $t$ 处连续，两端都趋于 $F_X(t)$。所以 $F_{X_n}(t)\to F_X(t)$。这对 $F_X$ 的每个连续点都成立，按定义 8.5 即得结论。

这里并不要求 $t-\varepsilon$ 和 $t+\varepsilon$ 是连续点。夹逼中在这两个门槛上取值的是同一个函数 $F_X$；让门槛从两侧靠回去时，用到的是 $F_X$ 在 $t$ 处的连续性。

## 8.4 同分布不等于几乎处处相等

既然同一次试验中的误差可以控制门槛概率，能不能反过来从门槛概率控制误差？先看最强的一种情形：两列门槛概率完全一样。

**判据 8.10（同分布）**　设 $X,Y$ 是实值随机变量，可以定义在不同的概率空间上。按第七章的约定，同分布是指在每个 Borel 集上给出相同概率。这等价于对每个 $t\in\mathbb R$ 都有 $F_X(t)=F_Y(t)$。

**证明。** 取 Borel 集为半直线 $(-\infty,t]$，便得到必要性。反之，令 $\mu,\nu$ 分别为 $X,Y$ 的分布，则两者都在这些半直线上取相同值。记 $\mathcal P$ 为这些半直线的集合，$\mathcal D=\{B\in\mathcal B(\mathbb R):\mu(B)=\nu(B)\}$。因为 $\mu,\nu$ 都是概率测度，$\mathcal D$ 包含全空间，且在取补与可数不交并下封闭；称这类集合族为 Dynkin 系。

这里用到的生成论证如下。取包含 $\mathcal P$ 的最小 Dynkin 系 $\mathcal L$（所有这类 Dynkin 系的交）。Dynkin 系在嵌套集合取差下封闭：若 $B\subseteq A$，则 $A\setminus B=(A^c\cup B)^c$。固定 $P\in\mathcal P$，所有满足 $P\cap B\in\mathcal L$ 的 $B\in\mathcal L$ 组成 Dynkin 系，且因 $\mathcal P$ 在交下封闭，它包含 $\mathcal P$。故 $P\cap B\in\mathcal L$ 对所有 $B\in\mathcal L$ 成立。再固定任意 $B\in\mathcal L$，对集合族 $\{A\in\mathcal L:A\cap B\in\mathcal L\}$ 重复此论证，得到 $\mathcal L$ 在有限交下封闭。于是 $\mathcal L$ 在有限并下也封闭，并可将任意可数并拆成不交并，所以它是 $\sigma$-代数。半直线生成 Borel $\sigma$-代数：取补及可数并可得开半直线，再作交可得开区间；每个开集是所含有理端点开区间的可数并。因此 $\mathcal D$ 包含全体 Borel 集，故两个分布相同。

若 $X,Y$ 定义在同一概率空间上，且 $\mathbb P(X=Y)=1$，则称二者**几乎处处相等**。这允许它们在概率为零的事件上取值不同。

**命题 8.11**　设 $X,Y$ 是同一概率空间 $(\Omega,\mathcal F,\mathbb P)$ 上的实值随机变量。若 $X,Y$ 几乎处处相等，则 $X,Y$ 同分布。

**证明。** 令 $N=\{X\ne Y\}$，则 $\mathbb P(N)=0$。对任意实数 $t$，$\{X\le t\}$ 和 $\{Y\le t\}$ 在 $N$ 之外是同一个事件。它们各自在 $N$ 内的部分，由命题 8.2 的单调性知概率均为零。由可加性，$\mathbb P(X\le t)=\mathbb P(Y\le t)$，所以按判据 8.10，二者同分布。

**例 8.12（每个门槛都相同，取值却总是相反）**　取样本空间 $\Omega=\{-1,1\}$，每个样本点的概率都是 $1/2$，所有子集都是事件。令 $X(\omega)=\omega$，并对每个 $n\ge1$ 令 $X_n=-X$。比较它们的分布，以及同一样本点上的取值。

**解。** $X$ 和 $X_n$ 都以概率 $1/2$ 取 $-1$，以概率 $1/2$ 取 $1$。它们的分布函数在 $t<-1$ 时为 $0$，在 $-1\le t<1$ 时为 $1/2$，在 $t\ge1$ 时为 $1$。于是每个 $X_n$ 都与 $X$ 同分布，且由定义 8.5，$X_n\xrightarrow{\mathrm d}X$。

但是对每个样本点都有 $|X_n-X|=2$。所以 $\mathbb P(X_n=X)=0$，并且 $\mathbb P(|X_n-X|>1)=1$ 对每个 $n$ 都成立。按定义 8.8，$X_n$ 不依概率收敛到 $X$。这同时否定了命题 8.9 和命题 8.11 的逆命题。

改变正负号只是把两个等可能的样本点交换了。每道门槛仍然分到同样多的概率，但在同一次试验中，两个读数怎样配对已经变了。分布函数记录前一件事，不记录后一件事。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1**　一次试验以概率 $1/3$ 直接输出 $0$，否则从 $[-1,1]$ 上的均匀分布中抽取一个数。记输出为 $X$。求 $F_X$，找出所有不连续点并给出跳跃大小，再分别求 $\mathbb P(-1/2<X\le0)$ 和 $\mathbb P(-1/2<X<0)$。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2**　设 $X$ 只取 $-1,0,1$，各以概率 $1/3$ 取到。对每个 $n\ge1$，令 $Y_n=X+(-1)^n/n$。直接用依分布收敛的定义证明 $Y_n\xrightarrow{\mathrm d}X$，并判断数列 $F_{Y_n}(0)$ 是否收敛。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3**　设 $X_1,X_2,\ldots$ 是同一概率空间上的实值随机变量，$C$ 是该空间上的常量随机变量 $C(\omega)=c$，其中 $c\in\mathbb R$。若 $X_n\xrightarrow{\mathrm d}C$，证明 $X_n\xrightarrow{\mathbb P}C$。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4**　设 $U$ 取值于 $(0,1)$，服从该区间上的均匀分布。在 $U$ 所在的概率空间上，对每个 $n\ge1$ 定义
$$
R_n=\frac{\lceil nU\rceil}{n},\qquad
S_n=\frac{\lceil n(1-U)\rceil}{n},
$$
其中 $\lceil x\rceil$ 是不小于 $x$ 的最小整数。证明对每个 $n$，$R_n$ 与 $S_n$ 同分布；证明 $R_n$ 依概率收敛到 $U$，而 $S_n$ 依分布收敛但不依概率收敛到 $U$。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5**　设 $X_1,X_2,\ldots$ 和 $X$ 是实值随机变量，不必定义在同一概率空间上。若 $X_n\xrightarrow{\mathrm d}X$，且 $F_X$ 在整个 $\mathbb R$ 上连续，证明
$$
\lim_{n\to\infty}\sup_{t\in\mathbb R}|F_{X_n}(t)-F_X(t)|=0.
$$
可以先挑选有限多个门槛，使 $F_X$ 在相邻门槛之间的增量很小。

</div>
