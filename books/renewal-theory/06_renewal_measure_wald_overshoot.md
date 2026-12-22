# 第六章　为什么最后一轮会改变更新计数的平均

维修合同在今天中午截止。截止前已经换了多少次零件，这个数可以直接从记录里找；下一次换件还要等多久，则取决于今天中午刚好截在一轮寿命的什么地方。若每轮平均用两天，简单用总时间除以两天，当然能猜到更新次数的量级。本章要问得更细：这个猜测为何在期望意义下成立，和真正的期望能差多少，以及这一差值为什么需要看穿过截止线的那一轮，而不是只数已完成的轮次。

## 6.1 更新测度把所有更新时间放在一张表里

设 $X_1,X_2,\ldots$ 是独立同分布的严格正实随机变量，均值为 $\mu\in(0,\infty)$。写 $S_0=0$、$S_n=\sum_{i=1}^nX_i$，并记
$$
N(t)=\max\{n:S_n\le t\},\qquad
\tau(t)=N(t)+1,\qquad B(t)=S_{\tau(t)}-t \quad(t\ge0).
$$
由于大数定律，$S_n\to\infty$，所以这些量几乎必然有限。$B(t)$ 是严格剩余时间：若 $t$ 恰是更新时刻，下一轮才是要等的那一轮。本章把 $0$ 时刻也作为更新测度里的一份质量，
$$
\mathcal U(C)=\sum_{n=0}^\infty\mathbb P(S_n\in C)
\quad\text{对 Borel 集 }C\subseteq[0,\infty).
$$
因此 $\mathcal U([0,t])=\mathbb E(N(t)+1)$，而不是 $\mathbb EN(t)$。

**引理 6.1（有限窗口都有有限期望计数）。** 对任意 $\lambda>0$，记 $\rho_\lambda=\mathbb E e^{-\lambda X_1}$，则 $0<\rho_\lambda<1$，并且
$$
\mathcal U([0,t])\le \frac{e^{\lambda t}}{1-\rho_\lambda}.
\tag{6.1}
$$

**证明。** $X_1$ 有限且严格为正，所以指数取值严格在零和一之间。由独立性及 Markov 不等式，$\mathbb P(S_n\le t)\le e^{\lambda t}\mathbb E e^{-\lambda S_n}=e^{\lambda t}\rho_\lambda^n$。对 $n\ge0$ 求和即得。这使得在随机轮数上作期望计算时，不必额外假设寿命有统一的正下界。

## 6.2 Wald 恒等式该用在哪一个轮次上

**定理 6.2（第一次严格越界与计数偏差）。** 对每个 $t\ge0$，
$$
\mathbb E S_{\tau(t)}=\mu\,\mathbb E\tau(t),\qquad
\mathbb EN(t)=\frac{t+\mathbb EB(t)}{\mu}-1 .
\tag{6.2}
$$

**证明。** $\tau(t)=\min\{n\ge1:S_n>t\}$，所以是否还要把第 $i$ 个寿命纳入越界和，由事件 $\{\tau(t)\ge i\}=\{S_{i-1}\le t\}$ 决定。这个事件只涉及前 $i-1$ 轮，因此和 $X_i$ 独立。对非负项用 Tonelli 定理，
$$
\mathbb E S_{\tau(t)}
=\sum_{i\ge1}\mathbb E[X_i\mathbf1_{\{S_{i-1}\le t\}}]
=\mu\sum_{i\ge1}\mathbb P(S_{i-1}\le t)
=\mu\,\mathbb E\tau(t).
$$
右边按引理 6.1 有限，再用 $S_{\tau(t)}=t+B(t)$ 和 $\tau(t)=N(t)+1$ 即得计数公式。

若直接把 $\tau(t)$ 换成 $N(t)$，要用的事件是 $\{S_i\le t\}$，已经含有 $X_i$，一般不能拆作独立乘积。截止前恰好完成往往偏向于短寿命；而是否需要试第 $i$ 轮，在开始这轮之前便已经决定。

## 6.3 一个局部计数界控制整个越界量

**引理 6.3（同样长的窗口移到后面也不会无限拥挤）。** 对 $a,h\ge0$，
$$
\mathcal U([a,a+h])\le\mathcal U([0,h]).
\tag{6.3}
$$

**证明。** 记 $\sigma=\min\{n\ge0:S_n\ge a\}$。若 $S_\sigma>a+h$，该窗无更新；否则从 $S_\sigma$ 处的第一次开始，未来的更新间隔仍独立同分布。具体而言，在每个事件 $\{\sigma=n\}$ 上，停止与已累计的时间只由 $X_1,\ldots,X_n$ 决定，未来变量因样本独立而保持原律。于是给定止于 $S_\sigma$ 的历史，窗中包括 $S_\sigma$ 的期望更新数为 $\mathcal U([0,a+h-S_\sigma])\le\mathcal U([0,h])$。对这个条件期望取平均即得结论。

**定理 6.4（越界卷积与期望更新率）。** 记 $g(u)=\mathbb E[(X_1-u)_+]$（$u\ge0$），其中 $z_+=\max(z,0)$。则
$$
r(t):=\mathbb EB(t)=\int_{[0,t]} g(t-s)\,\mathcal U(ds).
\tag{6.4}
$$
对每个固定 $h>0$，有
$$
r(t)\le\mathcal U([0,h])\sum_{0\le k\le\lfloor t/h\rfloor}g(kh).
\tag{6.5}
$$
特别地，$r(t)=o(t)$，因此 $\mathbb EN(t)/t\to1/\mu$。若 $\mathbb EX_1^2<\infty$，还有对所有 $t\ge0$ 的统一界
$$
r(t)\le \mathcal U([0,h])\left(\mu+\frac{\mathbb EX_1^2}{2h}\right)=:C_h .
\tag{6.6}
$$
于是 $-1\le \mathbb EN(t)-t/\mu\le C_h/\mu-1$。

**证明。** 在每条路径上，对每个 $S_n\le t$ 取 $(X_{n+1}-(t-S_n))_+$ 并求和。只有穿过 $t$ 的那一轮给出正项，恰等于 $B(t)$。给定 $S_n$ 后 $X_{n+1}$ 独立，非负求和可与期望交换，于是得式（6.4）。按 $t-s$ 所在的半开格 $[kh,(k+1)h)$ 分块，每块的 $\mathcal U$ 质量至多 $\mathcal U([0,h])$，而 $g(t-s)\le g(kh)$，从而得到式（6.5）。

由 $\mathbb EX_1<\infty$ 和支配收敛，$g(kh)\to0$。它的前 $\lfloor t/h\rfloor+1$ 项平均也趋于零，故式（6.5）是 $o(t)$。若二阶矩有限，因 $g$ 单调不增，正下标的和不超过 $h^{-1}\int_0^\infty g(u)\,du$。用 Tonelli 及 $\int_0^\infty (x-u)_+\,du=x^2/2$，该积分为 $\mathbb EX_1^2/2$；加上 $g(0)=\mu$ 就得到式（6.6）。最后用式（6.2）把越界界换成计数界。这个常数便于直接估算，但没有宣称是最优的统一上界。

**例 6.5（平均方向正确，偏差却不一定有极限）。** 若寿命恒为 $a>0$，$\mathbb EN(t)=\lfloor t/a\rfloor$。于是 $\mathbb EN(t)-t/a$ 在 $(-1,0]$ 内随观察相位循环。式（6.6）控制的是偏差的大小，不能由它推出存在一个不随 $t$ 变化的二阶修正。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1。** 设每个寿命取 $1,2$ 各有一半概率，取 $t=3/2$。直接计算 $\mathbb EN(t)$、$\mathbb ES_{N(t)}$、$\mathbb EB(t)$，核对式（6.2），并展示为什么用已完成轮数作 Wald 停时会给出错误答案。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2。** 对恒定寿命 $a$，用更新测度和式（6.4）直接算出任意实数 $t\ge0$ 的严格剩余寿命（包括恰逢更新时）。再求 $\mathbb EN(t)-t/a$ 的全部子列极限。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3。** 若 $X_i$ 服从率为 $\lambda>0$ 的指数分布，利用各 $S_n$ 的 Gamma 密度求 $\mathcal U$，再以相同分块思路计算 $\mathbb P(B(t)>y)$（$t,y\ge0$）或 $\mathbb EB(t)$，并求 $\mathbb EN(t)$。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4。** 若 $\mathbb P(X_1>x)=(1+x)^{-3/2}$（$x\ge0$），求 $g(u)$ 与 $\mu$。用式（6.5）及 $g(t)\mathcal U([0,t])\le r(t)$，证明 $r(t)$ 具有 $\sqrt t$ 量级：上下各有一个正的常数界。解释这个例子为何不与式（6.6）矛盾。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5。** 若每个寿命是两个独立的率一指数时间之和，把更新看作率一泊松过程每第二次到达。先以底层泊松过程在时刻 $t$ 的计数奇偶分别求条件期望，再求 $\mathbb EB(t)$，并据此算 $\mathbb EN(t)$ 的精确式及超出 $t/2$ 的偏差极限。

</div>
