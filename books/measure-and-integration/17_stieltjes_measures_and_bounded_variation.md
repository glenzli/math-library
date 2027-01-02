# 第十七章　Lebesgue–Stieltjes 测度与有界变差函数

账户余额可以平滑增长，也可以在某天突然跳一下。如果只记每一小段的增减，就希望能把增长和跳跃放进同一份测度。前面的条件分布计算已经用到了“一个分布函数对应一份概率律”；本章先证明这个对应，再处理可能同时增长与下降的有界变差曲线。此时总变差不是终值减初值，而是把正负变化分别记账。

## 17.1　从累计曲线反过来搬运均匀质量

设 $F:\mathbb R\to\mathbb R$ 单调不降、右连续，有有限尾极限，归一化为 $F(-\infty)=0$、$F(+\infty)=m\ge0$。若原函数初始极限非零，先减掉该常数即可；区间增量不会受影响。

**定理 17.1（Lebesgue–Stieltjes 测度）。** 存在唯一有限正 Borel 测度 $\mu_F$，使
$$
\mu_F((-\infty,x])=F(x),\qquad
\mu_F((s,t])=F(t)-F(s)\quad(s<t).
\tag{17.1}
$$
它的总质量为 $m$。任一点的质量等于相应右连续累计函数的跳跃：
$$
\mu_F(\{x\})=F(x)-F(x-).
\tag{17.2}
$$

**证明。** 若 $m=0$，取零测度。若 $m>0$，对 $0<u<m$ 令
$$
Q(u)=\inf\{x:F(x)\ge u\}.
$$
因两个尾极限，集合非空且有下界，故 $Q(u)$ 有限。任意 $x>Q(u)$ 都满足 $F(x)\ge u$，再用右连续令 $x$ 降到 $Q(u)$，便得 $F(Q(u))\ge u$。所以
$$
Q(u)\le x\quad\Longleftrightarrow\quad u\le F(x).
$$
这已证明 $Q$ 为 Borel 可测，并说明在 $(0,m)$ 上用长度测度取样再经 $Q$ 映射时，落在 $(-\infty,x]$ 的质量正是 $F(x)$。换句话说，取 $\mu_F(E)=\lambda(\{u\in(0,m):Q(u)\in E\})$，即得所需的测度。由半直线相减知第二个公式，有限 Borel 测度由这些半直线上的值唯一确定（它们对有限交封闭并生成 Borel 集）。从 $s\uparrow x$ 的累计值取极限，由测度从下连续得 $\mu_F((-\infty,x))=F(x-)$，所以单点质量为 (17.2)。

这也解释了[第十五章](15_regular_conditional_distributions_on_real_line.md)用右连续函数拼出条件概率律的那一步。右连续性不可改成只要求单调：若 $x_n\downarrow x$，半直线 $(-\infty,x_n]$ 递减到 $(-\infty,x]$，有限测度的从上连续必使累计函数右连续。区间选择 $(s,t]$ 也不是任意的：这正决定右端跳点归入哪一小段。

## 17.2　曲线可以向下走，但总变差只会累加

设 $G:[a,b]\to\mathbb R$ 右连续，在 $b$ 处只用区间内的左极限与函数值比较。记
$$
V(t)=\operatorname{Var}_{[a,t]}G
=\sup_{a=t_0<\cdots<t_n=t}\sum_{j=1}^n|G(t_j)-G(t_{j-1})| .
$$
假设 $V(b)<\infty$，$V(a)=0$。将 $G$、$V$ 在区间外用各自端点值延拓。变差在相邻区间相加：任一分割可以插入拼接点而不减去绝对增量，反向则可把两份近似最优分割拼起来。因此 $V$ 不减，且 $V(t)-V(s)\ge|G(t)-G(s)|$。

**命题 17.2（有界变差函数的符号测度）。** $V$ 右连续，且存在唯一有限符号测度 $\mu_G$，支撑在 $[a,b]$、$\mu_G(\{a\})=0$，使
$$
\mu_G((s,t])=G(t)-G(s)\quad(a\le s<t\le b).
$$
它的总变差测度恰为 $\mu_V$，因而
$$
|\mu_G|((s,t])=V(t)-V(s).
\tag{17.3}
$$

**证明。** 固定 $t<b$，用有限分割 $t=x_0<x_1<\cdots<x_n=b$ 逼近 $[t,b]$ 上的变差，误差小于任意给定 $\varepsilon>0$。把首点 $t$ 换成 $s\downarrow t$、$s<x_1$，分割和的变化因 $G$ 右连续而趋零。于是 $\liminf_{s\downarrow t}\operatorname{Var}_{[s,b]}G\ge\operatorname{Var}_{[t,b]}G-\varepsilon$。由变差的可加性，$V(s)-V(t)=\operatorname{Var}_{[t,b]}G-\operatorname{Var}_{[s,b]}G$，从而 $V(s)\downarrow V(t)$。端点 $b$ 由于右侧常数延拓也右连续。

令 $G_+=(V+G-G(a))/2$、$G_-=(V-G+G(a))/2$。两函数在区间内都非降、右连续，且在 $a$ 取零，故常数延拓后可用定理 17.1。令 $\mu_G=\mu_{G_+}-\mu_{G_-}$ 就得到所求增量；两正测度均无左端原子，支撑在 $[a,b]$。唯一性仍由半直线上的累计值给出。对总变差，$|\mu_G|\le\mu_{G_+}+\mu_{G_-}=\mu_V$。反向，分割 $(s,t]$ 为一列相邻半开区间，总变差测度至少为该分割上各小区间的 $|\mu_G((x_{j-1},x_j])|$ 之和。对分割取上确界，得 $|\mu_G|((s,t])\ge\operatorname{Var}_{[s,t]}G=V(t)-V(s)$。由唯一性，两个正测度相同。这里的总变差可由[第十章](10_radon_nikodym_and_lebesgue_decomposition.md)的 Hahn 分割得到，也等于对有限可测分割取绝对质量之和的上确界。

## 17.3　分部积分中，跳跃照样计入

**推论 17.3（对 BV 函数分部积分）。** 若 $h\in C^1([a,b])$，则
$$
\int_{(a,b]} h\,d\mu_G+\int_a^b h'(x)G(x)\,dx
=h(b)G(b)-h(a)G(a).
\tag{17.4}
$$

**证明。** 由 $h(b)-h(t)=\int_t^b h'(x)dx$，在 $(a,b]$ 上对 $t$ 积分。因为 $h'$ 有界、两个测度有限，可以用[第八章的 Fubini 定理](08_fubini_for_integrable_functions.md)分别处理 $\mu_G$ 的正、负部分。交换次序后，
$$
h(b)\mu_G((a,b])-\int_{(a,b]}h\,d\mu_G
=\int_a^b h'(x)\mu_G((a,x])\,dx
=\int_a^b h'(x)\bigl(G(x)-G(a)\bigr)\,dx.
$$
整理即得 (17.4)。如果在某个 $t_*$ 有跳跃，第一项积分中包含 $h(t_*)[G(t_*)-G(t_*-)]$，普通的 $\int hG'$ 不一定有这一项。[下一章](18_singular_measure_derivatives_and_absolute_continuity.md)将说明何时点态导数能把整个累计曲线恢复出来。

## 习题

<div data-mb-exercise="ch17-ex01">

**习题 17.1。** 令 $F(x)=0$（$x<0$）、$F(x)=x/2$（$0\le x<1$）、$F(x)=1$（$x\ge1$）。求 $Q(u)$、$\mu_F$ 的分解，并求 $\mu_F((1/2,1])$ 与 $\mu_F([0,1))$。

</div>

<div data-mb-exercise="ch17-ex02">

**习题 17.2。** 设 $F(x)=0$（$x\le0$）、$F(x)=1$（$x>0$）。证明不存在累计函数恰是 $F$ 的有限正 Borel 测度。只允许改动一个点时，怎样修正，得到的测度是什么？

</div>

<div data-mb-exercise="ch17-ex03">

**习题 17.3。** 在 $[0,2]$ 上取 $G(t)=t-3\mathbf1_{[1,2]}(t)$。求 $\mu_G$、$|\mu_G|$ 及总变差，比较总变差和 $|G(2)-G(0)|$。

</div>

<div data-mb-exercise="ch17-ex04">

**习题 17.4。** 沿用上题的 $G$，取 $h(t)=t^2$。用 $\mu_G$ 直接计算 $\int h\,d\mu_G$，再核对 (17.4)。说明如果误用 $\int hG'$ 会漏掉什么。

</div>

<div data-mb-exercise="ch17-ex05">

**习题 17.5。** 对 $a\le s<t\le b$，证明 $|G(t)-G(s)|\le|\mu_G|((s,t])$。进一步证明等号成立当且仅当 $G$ 在 $[s,t]$ 单调（允许恒定），并解释此时为什么没有正负增量互相抵消。

</div>

[本章习题解答](SOLUTIONS.md#第十七章)
