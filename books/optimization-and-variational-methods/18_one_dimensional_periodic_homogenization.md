# 第十八章　快慢材料轮流排开，为什么取倒数再平均

一根细杆由导热快慢不同的薄层轮流排成。稳态时穿过各层的热流相同，导热性差的地方要用更陡的温度斜率来传递同样的热量。薄层再薄，这种斜率的重新分配也不会消失。若直接把同一条温度曲线代入每个细尺度能量，只会看到导热系数的算术平均；允许曲线作细尺度修正，才会读出真正的有效系数。

## 18.1　周期函数变快时，只留下单周期的平均读数

固定实端值 $A,B$。取可测的 $1$ 周期函数 $a$，满足 $0<\lambda\le a\le\Lambda<\infty$ 几乎处处。设 $\varepsilon_n\downarrow0$（实际只需趋于零），记 $a_n(x)=a(x/\varepsilon_n)$、$b=1/a$、$b_n(x)=b(x/\varepsilon_n)$，令
$$
\bar b=\int_0^1 b(s)\,ds,\qquad a_{\rm h}=\frac1{\bar b}.
\tag{18.1}
$$
在 $L^2(0,1)$ 上，定义 $F_n(u)=\int_0^1 a_n(x)|u'(x)|^2\,dx$，当 $u\in H^1(0,1)$ 且 $u(0)=A,u(1)=B$；其他输入给 $+\infty$。端值按一维 $H^1$ 代表的连续取值读出。

**引理 18.1（周期平均）。** 若 $q$ 为任意有界的可测 $1$ 周期函数，$\bar q=\int_0^1 q$，则 $q(x/\varepsilon_n)$ 在 $L^\infty(0,1)$ 弱星趋于 $\bar q$，即对每个 $g\in L^1(0,1)$，有 $\int g(x)q(x/\varepsilon_n)\,dx\to\bar q\int g$。

**证明。** 对 $t\in\mathbb R$ 取原函数 $Q(t)=\int_0^t(q(s)-\bar q)\,ds$，它绝对连续且 $1$ 周期，故有界。任一子区间 $[c,d]$ 的偏差是
$$
\int_c^d(q(x/\varepsilon_n)-\bar q)\,dx=\varepsilon_n\,[Q(d/\varepsilon_n)-Q(c/\varepsilon_n)] .
\tag{18.2}
$$
右侧一致不超过 $2\varepsilon_n\|Q\|_\infty$。于是结论先对区间阶梯函数成立；用它们的 $L^1$ 稠密性和共同 $L^\infty$ 界，便推广到所有 $g\in L^1$。前导平均与边界从一层的哪个相位开始无关，(18.2) 给出了这一点的定量解释。

## 18.2　先从通量测试读出下界，再恢复微观斜率

**定理 18.2（周期层状的一维 $\Gamma$ 极限）。** 在 $L^2(0,1)$ 的范数拓扑下，$F_n$ 等度强制且 $\Gamma$ 收敛到
$$
F(u)=a_{\rm h}\int_0^1 |u'|^2\,dx
$$
对具有相同端值的 $H^1$ 函数成立，其余输入为 $+\infty$。对任意 $f\in L^2(0,1)$，$F_n(u)-2\int_0^1 f u$ 仍等度强制，且相同方式收敛到 $F(u)-2\int_0^1 f u$；其极小值也收敛。

**证明。** 先处理紧性。有限能量小于共同阈值时，$\lambda\|u'\|_2^2\le F_n(u)$，固定左端值再给 $\|u\|_\infty\le |A|+\|u'\|_2$，且
$$
|u(x)-u(y)|\le \|u'\|_2 |x-y|^{1/2}.
$$
由 Arzelà–Ascoli，这些函数在一致范数中相对紧，因而在 $L^2$ 中相对紧；这就是跨 $n$ 的共同紧性。

对下界，设 $u_n\to u$ 于 $L^2$；若能量下极限有限，取实现该下极限的有界能量子列。对它，$H^1$ 有界给弱收敛子列，极限必是 $u$；上面的紧性还说明可一致收敛，从而保留两端值。对任意实光滑测试 $\eta$，逐点完成平方得到
$$
a_n |u_n'|^2\ge 2\eta u_n'-b_n\eta^2.
$$
沿子列，第一项由 $u_n'\rightharpoonup u'$ 收敛，第二项由引理 18.1 收敛到 $\bar b\int\eta^2$。故 $\liminf F_n(u_n)\ge 2\int\eta u'-\bar b\int\eta^2$。对 $\eta$ 取上确界等于 $a_{\rm h}\int |u'|^2$：把测试空间由光滑函数按 $L^2$ 稠密性延到 $L^2$，再以 $\eta=u'/\bar b$ 完成平方。这也说明用的是弱导数可测试的通量，不能把两个只弱收敛的因子直接相乘。

对恢复序列，令 $\Delta=B-A$。当 $F(u)$ 有限时，直接指定导数并由 $A$ 积分：
$$
u_n'(x)=b_n(x)\bigl(a_{\rm h}u'(x)+c_n\bigr),\qquad
c_n=\frac{\Delta-a_{\rm h}\int_0^1 b_nu'}{\int_0^1 b_n}.
\tag{18.3}
$$
按定义 $\int_0^1 u_n'=\Delta$，两端值完全准确。引理 18.1 与 $\int u'=\Delta$ 给 $c_n\to0$，且分母一直至少为 $1/\Lambda$。对每个 $x\in[0,1]$，用 $u'\mathbf 1_{[0,x]}\in L^1$ 测试，可知 $u_n(x)\to u(x)$；导数有一致 $L^2$ 界，故 $u_n$ 一致有界并在 $L^2$ 中收敛。能量正好化为
$$
F_n(u_n)=\int_0^1 b_n\bigl(a_{\rm h}u'+c_n\bigr)^2\,dx
\longrightarrow \bar b\,a_{\rm h}^2\int_0^1 |u'|^2\,dx=F(u),
$$
其中用 $|u'|^2\in L^1$ 测试弱星平均，并用有界的 $b_n$ 与 $c_n\to0$ 消去交叉项与常数项。若 $F(u)=+\infty$，恢复条件自动成立。于是[第十七章的两条条件](17_gamma_convergence_and_equi_coercive_minima.md)都有了。

最后，负载项对 $L^2$ 连续，故保持 $\Gamma$ 极限。由 $\|u\|_2\le |A|+\|u'\|_2$，负载后的能量下界是 $\lambda\|u'\|_2^2-2\|f\|_2(|A|+\|u'\|_2)$。这既给共同实数下界，也使有界能量强制 $\|u'\|_2$ 有界，前述紧性仍成立。仿射插值满足端值并有有限极限能量；因此定理 17.4 给出极小值收敛。

## 18.3　用一个可以逐层核算的极小问题检验公式

**命题 18.3（零负载的精确解）。** 对每个 $n$，无负载问题的唯一极小解满足 $a_n u_n'=\Delta/\int_0^1 b_n$ 几乎处处，最小能量为 $\Delta^2/\int_0^1 b_n$。

**证明。** 对任一允许输入，Cauchy–Schwarz 给
$$
\Delta^2=\left(\int_0^1 \sqrt{a_n}\,u'\sqrt{b_n}\right)^2
\le \left(\int_0^1 a_n |u'|^2\right)\left(\int_0^1 b_n\right).
$$
等号当且仅当两因子在 $L^2$ 中成比例，即 $u'=c\,b_n$，由总增量 $\Delta$ 固定比例，左端值再固定积分常数。由引理 18.1，最小能量趋于 $a_{\rm h}\Delta^2$。因此真正要平均的是同一通量造成的温差，而不是同一斜率造成的通量。把 $u'$ 从任意固定宏观仿射曲线直接代进 $F_n$ 得到的是 $\bar a\,\Delta^2$，介质不均匀且 $\Delta\ne0$ 时一般不是可达到的最低极限。

## 习题

<div data-mb-exercise="ch18-ex01">

**习题 18.1。** 令 $A=0,B=1$，每周期前一半 $a=1$、后一半 $a=4$，且 $\varepsilon_n=1/n$。计算极小曲线在两层的斜率、通量、最小能量，并和直接代入 $u(x)=x$ 的能量比较。

</div>

<div data-mb-exercise="ch18-ex02">

**习题 18.2。** 证明 $a_{\rm h}\le\bar a=\int_0^1 a$，并给出等号充要条件。若两种材料以长度比例 $\theta:1-\theta$ 重复铺开，写出有效系数，并解释比平均斜率更关键的限制。

</div>

<div data-mb-exercise="ch18-ex03">

**习题 18.3。** 对引理 18.1 的 $q$ 与 $g\in W^{1,1}(0,1)$，用周期原函数证明 $|\int_0^1 g(q(x/\varepsilon_n)-\bar q)|\le C\varepsilon_n$，把 $C$ 明确写成端值与导数的量。这个估计是否需要 $1/\varepsilon_n$ 是整数？

</div>

<div data-mb-exercise="ch18-ex04">

**习题 18.4。** 沿用习题 18.1，将极小曲线记为 $u_n$。证明 $u_n\to x$ 一致且 $u_n'\rightharpoonup1$ 于 $L^2$，但 $\|u_n'-1\|_2$ 不趋零，算出它的准确值。

</div>

<div data-mb-exercise="ch18-ex05">

**习题 18.5。** 改设 $A=B=0$，负载 $f(x)=f_0$ 为常数。解出 $\Gamma$ 极限问题的唯一极小曲线与最小能量，说明有限尺度的最小能量以及近似极小曲线在 $L^2$ 下趋于什么。

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
