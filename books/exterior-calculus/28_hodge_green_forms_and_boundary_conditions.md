# 第二十八章　有边界时，哪两种条件能让 Hodge 能量不从边沿漏走

前面在闭流形上用分部积分把 Hodge Laplace 方程拆成两条一次方程；在那里所有边界项天然为零。在一张有边缘的曲面上，沿边缘的分量与垂直边缘的分量却是两份不同的信息。若把它们混在一处处理，“调和”甚至会允许原先能量证明排除的行为。本章从第二十章的 Green 恒等式重新读出这些分量，明确什么叫绝对边界条件、什么叫相对边界条件，并用函数和圆柱检验它们，而不预设一般有边界的 Hodge 分解。

## 28.1　先分清边界看到的两份迹

设 $M$ 为具有光滑边界的紧定向 Riemann 流形，$\iota:\partial M\hookrightarrow M$，$\nu$ 为外单位法向，边界取外法向先行的定向。对光滑 $k$-形式 $\alpha$，定义其切迹和法迹为
$$
\alpha_T=\iota^\ast\alpha,\qquad \alpha_N=\iota^\ast(\iota_\nu\alpha).
$$
后一条式子右边的 $\iota_\nu$ 是向量收缩，不是边界嵌入。它将阶数降一；对 $k=0$ 规定法迹为零。在边界点正交分解中，把切形式延成遇到法向即消失的形式，便有 $\alpha=\alpha_T+\nu^\flat\wedge\alpha_N$。例如在二维边界，标量函数只有切迹；一形式的法迹则是其向量代理在外法向的分量。

**命题 28.1（一次 Green 公式的迹形式）。** 若 $\alpha$ 是 $k$-形式、$\beta$ 是 $k+1$-形式，则
$$
(d\alpha,\beta)_M-(\alpha,\delta\beta)_M
=\int_{\partial M}\langle\alpha_T,\beta_N\rangle\,dS .
\tag{28.1}
$$

**证明。** 从第二十章已有的 Green 公式出发，边界项为 $\int_{\partial M}\iota^\ast(\alpha\wedge\star_M\beta)$。$\star_M$ 把切的 $\beta_T$ 变成带法因子的形式，拉回边界即零；而 $\star_M(\nu^\flat\wedge\beta_N)$ 在边界恰与 $\star_{\partial M}\beta_N$ 相同。后一符号可直接检查：$\nu^\flat$ 放在体积形式第一位，所以先与切标架的补项配对不需要再跨过法向。故剩余边界项就是 $\alpha_T\wedge\star_{\partial M}\beta_N$ 的积分，得到 (28.1)。证毕。

这个形式直接展示两种“零边界”各擦去哪一项。$\alpha_T=0$ 是切迹为零，不能据此说法迹也为零；$\beta_N=0$ 则相反。对 $d,\delta$ 的一次伴随只需要在配对的一端给出相应迹，而为二阶 Laplace 算子指定边界还需第二项。

## 28.2　二阶算子为什么各要两条边界式

取本书的非负号约定 $\Delta_H=d\delta+\delta d$。用 (28.1) 分别展开两个部分，对同阶 $\alpha,\beta$ 得
$$
\begin{aligned}
(\Delta_H\alpha,\beta)_M
={}&(d\alpha,d\beta)_M+(\delta\alpha,\delta\beta)_M\\
&+\int_{\partial M}
 \bigl[\langle(\delta\alpha)_T,\beta_N\rangle
       -\langle\beta_T,(d\alpha)_N\rangle\bigr]\,dS .
\end{aligned}
\tag{28.2}
$$
第一项边界来自 $d(\delta\alpha)$，第二项来自挪动 $\delta(d\alpha)$，两者符号相反。由此自然写出两套条件：
$$
\begin{array}{ll}
\text{绝对：}&\alpha_N=0,\quad (d\alpha)_N=0,\\
\text{相对：}&\alpha_T=0,\quad (\delta\alpha)_T=0.
\end{array}
\tag{28.3}
$$
同一套条件同时用于 $\alpha,\beta$，(28.2) 都不会有边界项：绝对条件让 $\beta_N$ 与 $(d\alpha)_N$ 没掉，相对条件让 $(\delta\alpha)_T$ 与 $\beta_T$ 没掉。

**定理 28.2（能量与星的边界对换）。** 对满足任一整套边界条件的光滑 $\alpha$，
$$
(\Delta_H\alpha,\alpha)_M=\|d\alpha\|_2^2+\|\delta\alpha\|_2^2 .
$$
故在这类形式中，$\Delta_H\alpha=0$ 与 $d\alpha=\delta\alpha=0$ 等价。Hodge 星把绝对条件换成相对条件，也反向把相对换成绝对，且将阶数从 $k$ 改为 $n-k$。

**证明。** 令 $\beta=\alpha$ 代入 (28.2)，两组迹的消失给第一式，零能量即两份一次微分都为零，反向由定义直接成立。星将切部分换成法部分、将法部分换成切部分，故 $\alpha_N=0$ 对应 $(\star\alpha)_T=0$。又因 $\delta\star\alpha=\pm\star d\alpha$，$(d\alpha)_N=0$ 对应 $(\delta\star\alpha)_T=0$。反向用 $\star\star$ 只差固定符号即得。中间符号不影响零迹，不能据此省掉任一条边界式。证毕。

这验证的是光滑形式上的 Green 恒等式、对称性与核的判别。椭圆自伴实现、完整分解及其与一般流形的绝对和相对上同调同构，还需要分析上的存在性与正则性，不能从此处的对称形式一步跳过去。可参阅 [Friedrichs 的原文](https://onlinelibrary.wiley.com/doi/10.1002/cpa.3160080408)；下一章先在有孔平面域直接算出两种一形式的核。

## 28.3　函数和一形式上的检查

对函数 $f$，绝对条件只留下 $(df)_N=\partial_\nu f=0$，是 Neumann 条件；相对条件只留下 $f|_{\partial M}=0$，是 Dirichlet 条件。若 $M$ 连通且边界非空，前者让调和函数只剩常数，后者只剩零；理由是能量为零给 $df=0$。没有边界条件时，不少非常值函数仍满足 $\Delta_Hf=0$，如欧氏圆盘的坐标函数 $x_1$。这时 (28.2) 的边缘通量恰好补偿正的体积分，说明闭情形的旧证法不能直接沿用。

对平面一形式 $a\,dx+b\,dy$，法迹是 $(a,b)\cdot\nu$；切迹则是 $(a,b)\cdot\tau$ 读在正定向边界单位切向 $\tau$ 上。如果形式已满足 $d\alpha=\delta\alpha=0$，只需分别再加一条法迹为零或切迹为零的条件，另一条自动满足；若只知道 $\Delta_H\alpha=0$，便不能先删掉第二条。这一区别在读边界数据时尤其重要。

## 习题

<div data-mb-exercise="ch28-ex01" data-mb-answer="ch28-ex01-answer">

**练习 28.1。** 在半径 $R$ 的平面圆盘取 $f=x_1$。计算 $\|df\|_2^2$ 和 $\int_{\partial M}f\partial_\nu f$，在 $\Delta_H f=0$ 时核对 (28.2) 的符号。

</div>

<div data-mb-exercise="ch28-ex02" data-mb-answer="ch28-ex02-answer">

**练习 28.2。** 对顶阶形式 $\alpha=f\,\operatorname{vol}_g$，说明绝对与相对条件分别要求 $f$ 满足什么标量条件。可用星先将它送到函数。

</div>

<div data-mb-exercise="ch28-ex03" data-mb-answer="ch28-ex03-answer">

**练习 28.3。** 取平直乘积圆柱 $[0,L]\times S^1$、度量 $ds^2+d\theta^2$。设 $\alpha=a(s)\,d\theta+b(s)\,ds$。分别写两种边界条件并求满足 $\Delta_H\alpha=0$ 的解。

</div>

<div data-mb-exercise="ch28-ex04" data-mb-answer="ch28-ex04-answer">

**练习 28.4。** 在圆环 $a<r<b$ 取两份一形式 $d\theta$ 和 $dr/r$。验证它们分别符合哪一套边界条件，并用 Hodge 星直接核对两者的关系。

</div>

<div data-mb-exercise="ch28-ex05" data-mb-answer="ch28-ex05-answer">

**练习 28.5。** 若 $\alpha$ 为绝对调和 $k$-形式、$f$ 为任意光滑 $k-1$ 形式，证明 $(df,\alpha)_M=0$；再用星给出一个对应的相对调和形式正交结论，并指出哪一条迹在 Green 公式中消失。

</div>
